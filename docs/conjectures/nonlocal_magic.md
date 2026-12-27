# CB optimality for the nonlocal stabilizer Rényi entropy

## The claim

P. Sierant, *Spectral geometry of nonlocal stabilizer entropy*, arXiv:2609.13106, Conjecture
"CB optimality" (`conj:cb`):

> For every pure state |Ψ⟩ and every bipartition N = n_A + n_B, the minimum in Eq. (eq:MNLsre) is
> attained at the computational-basis representative of Eq. (eq:cbstate),
> M_NL(Ψ) = M_2(Ψ_CB).

Here `M_2(Ψ) = -log₂ (2^{-N} ∑_P ⟨Ψ|P|Ψ⟩⁴)`, `M_NL` is the minimum of `M_2` over local unitaries
`V_A ⊗ V_B`, and `Ψ_CB = ∑_x μ_x |x⟩|x⟩` with the Schmidt coefficients `μ_0 ≥ μ_1 ≥ …` at the binary
integers `x`. Related formulations: arXiv:2607.07808, arXiv:2608.02745.

**Status: the general conjecture is open.** It is proved below for two classes of spectra.

## Proved in Lean

All declarations depend only on `propext`, `Classical.choice` and `Quot.sound`. Unless a full name is
given, they are in the namespace `StabilizerEntropy` (`QICLean/Entropy/Stabilizer/`).

| Statement | Declaration |
|---|---|
| Definitions of `2^{-M₂}`, `M₂`, `M_NL`, `Ψ_CB` | `stabilizerPurity`, `stabilizerRenyiEntropy`, `nonlocalEntropy`, `schmidtState` |
| `2^{-M₂(ψ)}` is the sum of `ψ` over all 3-dimensional cubes of `𝔽₂^N`, that is `2^{4N} ‖ψ‖_{U³}^8`, for every complex `ψ` | `stabilizerPurity_eq_gowersCubeSum` |
| Rearrangement inequality on `𝔽₂^n` for every system of linear forms and different nonnegative functions | `BinaryRearrangement.linearFormSum_le_of_isBinaryDecreasing` |
| **Permutation theorem**, all `n`, all spectra: among states with given moduli of the amplitudes (up to a permutation) the sorted one has the largest `2^{-M₂}` | `stabilizerPurity_le_of_rearrangement` |
| The same for a bipartite state and `Ψ_CB`, all `n_A`, `n_B` | `stabilizerPurity_le_schmidtState_of_norm_eq` |
| **CB optimality over all local unitaries**, spectra with steps at powers of two, all `n_A`, `n_B` (known: `thm:resDyadic` of the source, here with another proof) | `nonlocalEntropy_eq_of_dyadic` |
| **CB optimality over all local unitaries**, `n_A = n_B = n`, spectra with steps at the ranks `2^n - 2^i`, `i ≤ n - 2` | `nonlocalEntropy_eq_of_codyadic` |
| The inequalities for eight unitary matrices behind the last two rows | `boxWeight_le_one`, `boxWeight_compl_le_one` |

The permutation theorem covers local unitaries that permute basis vectors and multiply them by
phases. It does not imply the conjecture. The last two theorems concern all local unitaries, for
states given by their Schmidt decomposition `(U_A ⊗ U_B) Ψ_CB`.

### Idea of the proof for all local unitaries

Expanding the cube sum in the labels of the Schmidt vectors reduces the claim to
`F(l) = |∑_{cubes c} ∏_j U_j(c_j, l_j)|²` for eight unitary matrices on one side of the cut. Whatever
the matrices are, the marginal of `F` on four vertices outside a plane is `1`, and the marginal on a
plane and one more vertex does not depend on the last label. The bounds for eight projections follow from these
linear constraints and `F ≥ 0`: for ranks `2^k` from one marginal, for ranks `2^n - 2^k` from
inclusion–exclusion and a finite certificate that the kernel evaluates (`CubeCertificate`).

## Relation to other results

The source proves the conjecture for `min(n_A, n_B) = 1`, for dyadic staircases and for Schmidt rank
at most six. For `n = 3` the class `nonlocalEntropy_eq_of_codyadic` contains the flat spectrum of rank
seven, and for `n = 4` the flat spectra of ranks 12, 14 and 15, which are outside those classes.

A search on 2026-12-25 found no proof of the general conjecture. It found unrefereed notes, written
with AI tools, which we have not verified:

* Schmidt rank seven at all cuts: H. Xiao, Zenodo 10.5281/zenodo.24432657.
* All spectra for `n_A = n_B = 3`, and at larger cuts well separated amplitudes and lists with two or
  three exceptional amplitudes on equal registers, including flat ranks 15 and 30: Y. Yu,
  Zenodo record 24571412. The uniformity of the marginals on four vertices is used there as well.
* Rank eight at all cuts: repository `Saturnboots/quantum-research-notes`.

If these are correct, they contain our class for `n = 3`. For `n ≥ 4` it contains spectra that we did not find
there, for instance `n = 4` with twelve equal coefficients followed by further steps at
ranks 14 and 15.

## Computer-assisted, not in Lean: steps at both `2^k` and `2^n - 2^k`

Claim: for `n_A = n_B = n`, CB optimality holds for every spectrum whose steps `μ_r ≠ μ_{r-1}`,
`0 < r < 2^n`, lie at ranks `r = 2^k` or `r = 2^n - 2^i` with `i ≤ n - 2`. This class contains the
two classes proved in Lean.

Argument. As in Lean, the claim reduces to bounding the box weight of eight sets for eight unitary
matrices. Each set is a subgroup `B_k` (type A) or the complement of `1 + B_i` (type C). Expand the
type C indicators by inclusion–exclusion. The bound then follows from one pointwise inequality on
`{0,1}^8`, with equality on the sets of vertices that a cube can produce:

`target ≤ ∑_I c_I 1[I] + ∑_{P,j} z_{P,j} (1[P ∪ j] - x_j 1[P])`.

Here `I` runs over independent sets, whose weights do not depend on the matrices, and `x_j` is the
density of the set at vertex `j`. The second sum vanishes identically by `boxWeight_plane_add_vertex`.
The densities `x_j` range over a polytope fixed by the ordering of the levels: A densities are at most
`1/2`, or the vertex is unrestricted; C densities are at most `1/4`; distinct levels differ by a
factor of at least 2, and ties are allowed. Choose `c` per vertex of this polytope and one `z` for the
whole polytope. The inequality is then linear in `x`, so it holds at every admissible `n`.

The script `nonlocal_magic_mixed_lp.py` runs over the 30 orderings up to the affine group, all type
assignments and all unrestricted top segments. It solves these linear programs with HiGHS in floating
point. For a strict ordering it uses the polytope with ratio at least 1. Where that fails (270 cases,
all with three or four type A vertices), it splits into every weak ordering with ratio at least 2.
**Every case has a certificate**: 15330 cases (ordering, types, unrestricted top segment), with 36480
linear programs for weak orderings (run of 2026-12-25, four workers, about 18 minutes). The rule for the sets of vertices a cube can
produce was checked against all cubes for `n = 3, 4` in 75 random assignments: it never excludes a
pattern that occurs. Caveats:
these are floating-point feasibility results, and none of this is in Lean.

**Exact rational certificates.** The floating-point solutions were taken from the dual simplex with
an `ℓ¹` objective, so that they are basic. They were then rounded to rationals with denominators up
to `10⁶`, `10⁹` or `10¹²` and checked with exact integer arithmetic. 15294 of the 15330 cases (99.8%)
have an exact certificate this way. The other 36 resist simple rounding. All of them have no
unrestricted vertex, and their type A vertices form an affine plane or three vertices of one (for
example the identity ordering with type A vertices `{4, 5, 6, 7}`, or ordering
`0,1,2,4,7,3,5,6` with type A vertices `{0, 3, 5, 6}`). An exact re-solve on the active set with
rational Gaussian elimination was too slow here, so these 36 cases remain floating-point only.

## Only numerical

* Monotone ascent over local unitaries from random starts (`d = 4, 8, 16`) found no violation, and none for the stronger
  statement with eight independent operators of prescribed singular values (`d = 4, 8`).
* The linear program given by the two marginal properties and `F ≥ 0` has the conjectured value for
  every sampled 8-tuple of ranks at `d = 4`, for the flat ranks 3, 6, 7, 12, 14, 15 also inside twice the
  minimal dimension except 7, 14, 15, and for every sampled 8-tuple from `{2^k} ∪ {2^n - 2^k}`
  (`n = 3, 4`). A proof for that union would extend the two theorems to staircases with steps at both
  kinds of ranks.

## Open

* The general conjecture. The linear program is not sharp for flat rank 5 at `d = 8` (325 against
  313), so its constraints do not suffice. A targeted search for that case found nothing: about
  1800 ascent runs over eight independent unitary matrices reached the CB value and never exceeded
  it. One constraint the linear program does not use: for every frame `f` and its complementary
  frame, the amplitudes `a(l_f, l_{f^c})` form a unitary matrix, not merely one whose squared moduli
  are doubly stochastic. A semidefinite relaxation built on this is the next candidate.
* An exact (rational) version of the certificates above, and their formalization.
* The class `2^n - 2^i` at unbalanced cuts. By the padding argument of the source this is
  equivalent to balanced optimality for spectra with steps at `2^m - 2^i` and `2^m` inside `n > m`
  bits: an ambient-dimension question. The analogue of the linear program has three states per
  vertex (outside `B_m`, in `B_m` outside the coset, in the coset) and 6561 rows. With the exact
  support of the cubes it is feasible for flat rank 3 at the cut `2|3`, but one instance takes
  about 75 s, and the coarse closure rule for the support used in the balanced case is too large
  here (349 patterns against 213), which makes the program infeasible. A uniform certificate over
  all cases has not been attempted. Separately, the eight-matrix inequality at `n_A = 3`,
  `n_B = 4` held for three spectra of rank at most seven in about 70 ascent runs.
* A tempting induction over qubits fails in its simplest form: if one qubit is split off and the rest of
  the code state is replaced by an arbitrary vector, the comparison with block-diagonal operators in
  fixed bases is violated by about `7 · 10⁻⁵`.
