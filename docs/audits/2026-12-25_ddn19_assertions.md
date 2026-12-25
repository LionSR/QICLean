# The assertions of arXiv:1903.05373 against the library

De las Cuevas, Drescher and Netzer, *Separability for mixed states with operator Schmidt rank two*
(`Separable_final.tex`, lines 184–1400), compared with the signatures of QICLean and TNLean. Numbers
in brackets are source lines.

**How far this was checked.** The source was read once in full. For the entries called proved the
signature was read. For the entries called missing, names and docstrings of both libraries were
searched with several keywords, so an unusual name can have been overlooked. Theorem 1 and
its corollary on channels were formalized together with this comparison. The proof of the first
remark below is by hand and not formalized; the example against the method
and the equality of the two ranks were also checked numerically in one case each. The numbers of
lines are estimates for Lean and are untested.

| Part | Proved | Narrower | Missing | Wrong |
|---|---|---|---|---|
| Decompositions and ranks | 1 | 2 | 7 | 0 |
| Separable states and minimal operator systems | 1 | 0 | 5 | 0 |
| Two sites | 1 | 0 | 6 | 1 |
| Consequences | 3 | 0 | 1 | 0 |
| Several sites | 0 | 0 | 7 | 0 |
| total | 6 | 2 | 26 | 1 |

The library has the theorem for two sites and its consequence for channels. It has no form for
several sites, and no separable rank or purification rank.

## Two remarks on the source

**The two ranks of a Hermitian matrix agree for every number of sites.** The source proves
\(\mathrm{osr}\le\mathrm{hosr}\le2^{n-1}\mathrm{osr}\) [1211–1216] and leaves open whether the bound
can be improved [1397]. The following short argument shows \(\mathrm{hosr}(\rho)=\mathrm{osr}(\rho)\)
for every Hermitian \(\rho\). Let \(L_k\) be the span of the matrices \((\mathrm{id}\otimes\varphi)(\rho)\) on the first
\(k\) sites, for all functionals \(\varphi\) on the others. Its dimension is the operator Schmidt
rank at this cut. As \(\rho\) is Hermitian, \(L_k\) is closed under adjoints, so it has a basis
\((E^k_\alpha)_\alpha\) of Hermitian matrices. Since \(L_{k+1}\subseteq L_k\otimes\mathcal M_{d_{k+1}}\),
one can write
\(E^{k+1}_\beta=\sum_\alpha E^k_\alpha\otimes A^{[k+1]}_{\alpha,\beta}\), and the matrices
\(A^{[k+1]}_{\alpha,\beta}\) are unique. The adjoint of this equation has the same form, so they are
Hermitian. Consequences:

- Theorem 2 [273–299] holds for \(\mathrm{osr}(\rho)=2\), without the assumption that the local
  matrices are Hermitian.
- The case \(\mathrm{osr}=2\), \(\mathrm{hosr}>2\) of the last table [1356] does not occur.
- The condition of linear independence in [1248–1271] and [1279–1291] is not needed.

**The method can fail when \(A\) and \(B\) have a common kernel.** In case 2 the source says that
\((C_{ii},D_{ii})\) lies on an extreme ray whenever \(C_{ii}A+D_{ii}B\) is not positive definite
[802–804]. With a common kernel no combination is positive definite, and the vector can be interior.
Example: \(A=\mathrm{diag}(1,0,0)\), \(B=\mathrm{diag}(0,1,0)\),
\(C=\begin{pmatrix}1&1/2\\1/2&1\end{pmatrix}\), \(D=\mathrm{diag}(1,2)\). Then
\(A\otimes C+B\otimes D\ge0\), the two vectors \((1,1)\) and \((1,2)\) are linearly independent, and
the method takes them as the extreme rays. The resulting matrices \(H_1=2C-D\) and \(H_2=D-C\) are
not positive semidefinite. The remedy is to split off the common kernel at the beginning; the source
does this only when all vectors are proportional.

## Decompositions and ranks

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 195–200 | operator Schmidt rank of a bipartite matrix | proved | `Matrix.operatorSchmidtRank_minimal`: the least number of product terms is the dimension of the span of the blocks |
| 373–388 | operator Schmidt rank of \(n\) sites as the least bond dimension | narrower | TNLean: `isOpenMPS_paired_iff_internal_operatorSchmidtRank_le`, equal local dimensions; the rank itself is not defined there |
| 393–409 | Hermitian operator Schmidt rank | missing | definition, 30 lines |
| 413–424 | separable rank | narrower | `Matrix.IsSeparable` for two sites, without the number of terms; 40 lines for \(n\) sites |
| 428–433 | purification rank | missing | definition, 20 lines. The purifications of TNLean concern tensors that are fixed points |
| 444 (i) | the three ranks are 1 together | missing | 60 lines; for two sites the main step is `Matrix.exists_smul_posSemidef_of_kronecker_posSemidef` |
| 445 (ii) | \(\mathrm{osr}\le\mathrm{puri}^2\) | missing | 40 lines for two sites, from `Matrix.operatorSchmidtRank_mul_le` |
| 445 (ii) | equality for pure states | missing | 60 lines |
| 446–449 (iii) | \(\mathrm{osr}\le\mathrm{sep}\) and \(\mathrm{puri}\le\mathrm{sep}\) | missing | 80 lines |
| 452 | the ranks are separated from each other | missing | results of another article |

## Separable states and minimal operator systems

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 464–504 | spectrahedra, free spectrahedra, minimal operator systems | missing | definitions, 60 lines; `Channel/OperatorSystem` concerns subspaces of a matrix algebra |
| 513–540 | separable decompositions with left factors in \(V\) and membership in \(C^{\min}\) | missing | 80 lines |
| 578–608 | without the condition on the left factors this fails | missing | 120 lines with an explicit separable decomposition. The source uses that a positive partial transpose suffices for \(3\times2\), which is not in the library. The matrix \(\sigma_3\) [605] is \(\sigma_x\) |
| 616–618 | if the free spectrahedron is minimal, all \(\rho\) are separable | missing | 15 lines after the theorem |
| 620–623 | simplex cones: separable with at most \(m\) terms | missing | 60 lines, by the argument of the next entry |
| 625–629 | two Hermitian terms: separable with at most two terms | proved | a special case of Theorem 1; `Matrix.exists_posSemidef_pair_of_finrank_le_two` gives fixed factors for a whole space |

## Two sites

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 672–683 | Hermitian factors without more terms | missing | 60 lines; a Hermitian basis comes from `Submodule.finrank_inf_selfAdjoint` |
| 208–226 | operator Schmidt rank two implies separable with two terms | proved | `Matrix.PosSemidef.exists_posSemidef_factors_of_operatorSchmidtRank_le_two`, `Matrix.PosSemidef.isSeparable_of_operatorSchmidtRank_le_two` |
| 743–838 | the method | wrong in case 2 | see above; as an algorithm it is not needed for the theorem |
| 845–880 | the example \(\tfrac12(I\otimes I+\sigma_x\otimes\sigma_x)\) | missing | 40 lines |
| 907–926 | for diagonal \(\rho\) the ranks are the rank, the nonnegative rank and the positive semidefinite rank of a matrix | missing | 150 lines with the two definitions |
| 930–934 | rank two of a nonnegative matrix implies nonnegative rank two | missing | 50 lines, directly by the cone in the plane or from the theorem |
| 940–955 | \(\mathrm{osr}=2\), \(\mathrm{hosr}=2\) and \(\mathrm{sep}=2\) are equivalent and imply \(\mathrm{puri}=2\) | missing | 50 lines after the entries above |
| 980–988 | states of operator Schmidt rank three with unbounded purification rank | missing | rests on a family of nonnegative matrices of another article; several hundred lines |

## Consequences

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 1027–1028 | a map is entanglement breaking if and only if its Choi matrix is separable | proved | `Matrix.isEntanglementBreaking_iff_isSeparable_choiMatrix` |
| 1032–1034 | a channel with image of dimension two is entanglement breaking | proved | `Matrix.isEntanglementBreaking_of_finrank_range_le_two`, for dimension at most two. The reference to the corollary on simplex cones [1045] should be to the theorem, since \(P_\alpha,Q_\alpha\) need not be Hermitian |
| 1050 | the same without trace preservation | proved | the same declaration; complete positivity suffices |
| 1069–1072 | the entanglement of purification is at most \(\log2\) | missing | 80 lines with the definition: two product terms give a purification of Schmidt rank at most two |

## Several sites

| Lines | Assertion | Status | Counterpart |
|---|---|---|---|
| 273–299 | Hermitian operator Schmidt rank two implies separable with bond dimension two | missing | 150 lines, see the last section |
| 321–331 | \(\mathrm{osr}\le\mathrm{hosr}\) and \(\mathrm{osr}\le\) tensor rank | missing | 30 lines |
| 1211–1216 | \(\mathrm{hosr}\le2^{n-1}\mathrm{osr}\) | missing, improvable | equality holds, see above; 150 lines |
| 1248–1271 | several Hermitian matrices with common factors | missing | follows from the same argument, with \(L_k\) for all \(\rho_i\) together |
| 1279–1291 | separable for linearly independent local matrices | missing | a special case of the theorem once the ranks agree |
| 1303–1318 | \(\mathrm{hosr}=2\) and \(\mathrm{sep}=2\) are equivalent and imply \(\mathrm{puri}=2\) | missing | 40 lines after the entries above |
| 1338–1343 | a family with \(\mathrm{osr}=3\) and unbounded purification rank | missing | a result of another article |

## The theorem for several sites

It needs neither spectrahedra nor Hermitian factors. Let \(V_k\) be the span of the matrices
\((\varphi\otimes\mathrm{id})(\rho)\) on the sites after the first \(k\). Then
\(V_k\subseteq\mathcal M\otimes V_{k+1}\), and \(\dim V_k\le2\) by assumption. For each \(k\),
`Matrix.exists_posSemidef_pair_of_finrank_le_two` gives positive semidefinite
\(\sigma^k_0,\sigma^k_1\in V_k\), which depend only on \(V_k\). Applied to
\(\sigma^k_\alpha\in\mathcal M\otimes V_{k+1}\), it gives
\(\sigma^k_\alpha=\sum_\beta\tau^{[k+1]}_{\alpha,\beta}\otimes\sigma^{k+1}_\beta\) with positive
semidefinite \(\tau^{[k+1]}_{\alpha,\beta}\). These are the local matrices of bond dimension two.
