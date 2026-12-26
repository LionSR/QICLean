# The assertions of arXiv:1810.02428 against the library

Nachtergaele, Sims and Young, *Quasi-locality bounds for quantum lattice systems. Part I*, compared
with QICLean. The first column gives the labels of the TeX source. Only the parts the library uses
are compared: decay functions, propagation bounds, and the difference of two dynamics. Names without
a namespace are in `ManyBody`; `IsDecayFunction` and `HasDecayBound` are the predicates of a decay
function and of a finite interaction norm.

**How far this was checked.** The compared parts are Section 2 up to and including Lemma
`lem:normbd`, Section 3.1, Theorem `thm:continuity`, and the whole Appendix; their TeX source was
read in full. The start of Section 4 was read; of the other parts only the headings and single
statements. All places of this source cited in Lean files were compared with it. For entries called
proved the signature was read. The results marked "new" were added with this comparison and compiled.
For entries called missing, names and docstrings were searched with several keywords, so an unusual
name can have been overlooked.

| Part | Proved | Narrower | Missing | Wrong or imprecise | Quoted from others |
|---|---|---|---|---|---|
| Section 2, dynamical equations | 5 | 1 | 1 | 0 | 1 |
| Section 3.1, propagation bounds | 11 | 0 | 0 | 0 | 0 |
| Section 3.3, difference of two dynamics | 2 | 0 | 0 | 1 | 0 |
| Appendix, decay functions | 13 | 0 | 0 | 6 | 0 |
| Appendix, interaction bounds | 8 | 0 | 1 | 2 | 0 |
| total | 39 | 1 | 2 | 9 | 1 |

## Conventions of the comparison

- The library works on finite graphs with finite-dimensional sites. The source has a countable metric
  space and any Hilbert spaces. The constants of the library do not depend on the graph, so its
  bounds are the finite-volume bounds of the source, uniform in the volume.
- The distance is that of a graph, with integer values and the value infinity between components. The
  source allows any metric. Statements on noninteger distances have no counterpart.
- The source solves \(U'=-iHU\) on an interval \(I\) from any initial time \(s\). The library solves
  \(U'=iHU\) on \([0,1]\) and writes \(U(t,s)=U(t)U(s)^\dagger\). A change of sign and a rescaling of
  time pass between them.
- In the source \(\lVert\Phi(t)\rVert_F\) is locally bounded. In the library a continuous bound
  \(b(t)\ge\lVert\Phi(t)\rVert_F\) is given. On a finite graph with \(F>0\) the norm itself is
  continuous and can be taken.
- In finite dimension strong and norm continuity agree.

## Section 2, dynamical equations

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| `prop:st_cont_prods` | products and sums of strongly continuous families | proved | continuity of matrix products, in Mathlib |
| `tdseqn` | Schrödinger's equation has a unique solution | quoted | from Reed and Simon |
| `dyson` | the Dyson series is the solution | missing | the solution is constructed by contraction; the series is not used for time-dependent Hamiltonians |
| `prop:sols` (i) | existence and uniqueness | proved | `MatrixEvolution.exists_solution_Icc`, `MatrixEvolution.eq_of_hasDerivWithinAt_Icc` |
| `prop:sols` (ii), (iii) | weak solutions, and solutions on a dense set of vectors | proved | in finite dimension the same as (i) |
| `prop:sols` (iv) | the inverse solves the adjoint equation | narrower | for Hermitian generators, where the inverse is the adjoint |
| `prop:sols` (v), `co-cycle_rel` | unitarity and the cocycle property | proved | `MatrixEvolution.mem_unitaryGroup_of_hasDerivWithinAt_Icc`, `hasDerivWithinAt_propagator_between` |
| `lem:normbd` | norm bound for \(V'=-i[A,V]+B\) | proved | `MatrixEvolution.norm_le_of_hasDerivWithinAt_commutator_add` |

Section 2.3 and Section 3.2, unbounded Hamiltonians: out of scope, since all sites of the library
are finite-dimensional. For bounded terms on single sites the result of Theorem `thm:lrb2`, that they
do not enter the bound, is contained in the entry for Theorem `thm:lrb`.

## Section 3.1, propagation bounds

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| `F:int`, `F:conv` | decay functions | proved | the definition `IsDecayFunction` |
| `weightedF` | weighted decay functions | proved | `IsDecayFunction.mul_weight` (new) |
| `intnorm`, `Fnorm_sum_bd` | the norm of an interaction | proved | the definition `HasDecayBound` |
| `Fnorm_term_bd` | decay in the diameter of the support | proved | `HasDecayBound.weight_le` (new) |
| after `Fnorm_term_bd` | sums of interactions have finite norm | proved | `HasDecayBound.sumElim` |
| `thm:lrb` | the propagation bound with the smaller of the two sums over a boundary | proved | `norm_commutator_propagator_le_of_continuousOn`, `norm_commutator_propagator_between_le` (new). The sum is over both boundaries at once, which is at most the smaller one |
| after `thm:lrb` | normalization \(C_F=1\) | proved | `IsDecayFunction.const_mul` (new) |
| after `thm:lrb` | the bound with the factor \(e^{-g(d(X,Y))}\) | proved | the propagation bound with `sum_stretchedDecayFunction_le_exp_mul`, for \(g(r)=cr^\alpha\); for any weight it is the monotonicity of \(g\) |
| `lr_traditional` | the bound with a velocity | proved | the case \(\alpha=1\) of the last entry with \(e^x-1\le e^x\); not stated separately |
| `lem:normpresapp` | the integral inequality for the commutator | proved | `MatrixEvolution.norm_commutator_le_add_integral` |
| `lem:normpresapp` | only terms that cross the boundary of the region occur | proved | in the proof of `norm_commutator_propagator_le_of_continuousOn`, from `MatrixEvolution.mem_of_hasDerivWithinAt_Icc` (new) |

## Section 3.3, difference of two dynamics

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| `thm:continuity` (i) | two interactions | proved | `norm_propagator_sub_propagator_le` (new). Only one of the interactions needs a bound besides the difference; the smaller exponent follows by exchanging them |
| `thm:continuity` (ii) | two volumes | proved | `norm_propagator_sub_propagator_le_of_subset` (new) |
| after `thm:continuity` | nontrivial if the distance to the removed region is small | wrong or imprecise | it has to be large: `docs/paper-gaps/nsy19_decay_functions.tex` |

The rest of Section 3.3, the infinite-volume dynamics and its continuity: out of scope, since the
library states finite-volume bounds uniform in the volume instead of limits.

## Appendix, decay functions

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| `growth_of_balls`, `F-regular` | a decay function bounds the size of balls | proved | `IsDecayFunction.card_graphBall_mul_le` (new) |
| `latticeF`, `poly_F_bd` | powers; \(C_F\le2^p\lVert F\rVert\) | proved | `isDecayFunction_rpow` (new), `isDecayFunction_stretchedDecayFunction_of_sum_le` |
| before `baseF` | regular if \(F(r)\le Cr^{-\nu}\) | wrong or imprecise | the inequality has to be reversed: `docs/paper-gaps/nsy19_decay_functions.tex` |
| `baseF`, `nu-reg-F-function` (i) | \((1+r)^{-(\nu+1+\epsilon)}\) on a regular space | proved | `exists_isDecayFunction_stretchedDecayFunction_of_lt`, which assumes a growth bound for spheres |
| `nu-reg-F-function` (ii) | regular if all \((1+r)^{-(\nu+\epsilon)}\) are decay functions | wrong or imprecise | false: `docs/paper-gaps/nsy19_decay_functions.tex` |
| `app:sec_weight_F` | \(\lVert F_g\rVert\le\lVert F\rVert\) and \(C_{F_g}\le C_F\) | proved | `IsDecayFunction.mul_weight` (new) |
| `app:sec_weight_F` | sums, multiples and compositions of weights are weights | proved | immediate from the three conditions on the weight; not stated |
| `app:sec_weight_F` | an interaction with polynomial decay | wrong or imprecise | sign of \(\epsilon\) in the exponent: `docs/paper-gaps/nsy19_decay_functions.tex` |
| `app:sec_weight_F` | \(e^{-ar}\) is not a decay function on \(\mathbb Z^\nu\) | proved | `natCast_add_one_le_of_exp_convolution`, on paths (new) |
| `weighted_decay` | sums over a distant region | proved | `sum_stretchedDecayFunction_le_exp_mul`, for \(g(r)=cr^\alpha\) |
| `sec:3_common_weights` | \(r^\mu\) | proved | `stretchedDecayFunction_mul_le` |
| `sec:3_common_weights` | \(r/(\log r)^p\) | proved | `Real.monotone_logWeight`, `Real.logWeight_add_le` (new) |
| `sec:3_common_weights` | \(\log(1+r)\) | proved | the power \((1+r)^{-1}\) is submultiplicative; used in `isDecayFunction_rpow` and in the stretched exponentials |
| `prop:mod_F_1` | constant values up to a distance \(a\) | wrong or imprecise | the bound of the norm needs \(a\ge1\): `docs/paper-gaps/nsy19_decay_functions.tex`. Repaired: `IsDecayFunction.step` (new) |
| `prop:mod_F_1` | the bound of the convolution constant | proved | `IsDecayFunction.step` (new) |
| `prop:mod_F_2` (i) | dilation; bound of the norm | proved | `isDecayFunction_rpow` with `IsDecayFunction.mul_weight` (new) |
| `prop:mod_F_2` (i) | \(C_{\tilde F}\le2^p\lVert\tilde F\rVert\) | wrong or imprecise | false; the sum of the power without the weight has to occur: `docs/paper-gaps/nsy19_decay_functions.tex` |
| `prop:mod_F_2` (ii) | translation | proved | `IsDecayFunction.translate` (new), with the slightly better factor \(1/F(a)\) |
| after `prop:mod_F_2` | \(F(\lfloor r\rfloor)\) | wrong or imprecise | correct for the weighted powers of the proposition, but Corollary `cor:pth-mom-F-norm` uses it for any base function. Nothing changes at integer distances |

## Appendix, interaction bounds

| Place | Assertion | Status | Counterpart |
|---|---|---|---|
| `RclosetoX` | terms near a region | proved | `HasDecayBound.sum_meeting_le` (new) |
| `RfarfromX` | weighted terms far from a region | proved | `HasDecayBound.sum_mul_sum_sum_le` (new) |
| `app:cor:int_bd` | commutators with the terms of another interaction, near and far | proved | `HasDecayBound.sum_meeting_le`, `HasDecayBound.sum_norm_commutator_le` (new), before integration over the time |
| `it_mom_bd` | iterated moments | missing | not needed: `HasDecayBound.sum_mul_sum_neighborhood_le` avoids them |
| `smalldiambd` | terms at a site | proved | `HasDecayBound.sum_meeting_le` for one site and all sites (new) |
| `largediambd` | terms of large diameter | proved | `HasDecayBound.sum_card_rpow_mul_le`, \(p=0\) (new) |
| `lem:pmom` | moments in the size of the support | proved | `HasDecayBound.sum_card_rpow_mul_le` (new) |
| `cor:pth-mom-F-norm` | moments have finite norm for a weaker weight | proved | `HasDecayBound.sum_card_rpow_mul_le` and the monotonicity of \(g\); not stated separately |
| `cor:pth-mom-F-norm` | the resulting function is a decay function for any base function | wrong or imprecise | shown only for the powers, see the last entry of the previous table |
| `lem:weight_int_dec` | sums over neighbourhoods | proved | `HasDecayBound.sum_mul_sum_neighborhood_le` (new); the source is the case \(l\le d/3\) |
| proof of `lem:weight_int_dec` | the indicator \(\chi_1\) | wrong or imprecise | harmless: `docs/paper-gaps/nsy19_decay_functions.tex` |

## Sections 4 to 7

- **Section 4, local approximations:** out of scope for this comparison, because the source needs
  general states where the library has the normalized trace. The library uses
  `norm_sub_regionExpectation_le` for spin systems and `IsLocalExpectation` for nets.
- **Section 5, quasi-local maps:** out of scope. It treats maps with values in the infinite-volume
  algebra, among them Theorem `thm:dyn_diff` on the locality of the difference of two dynamics.
- **Section 6, the spectral flow:** out of scope. The library follows Bachmann, Michalakis,
  Nachtergaele and Sims for the spectral flow, see `Hamiltonian/SpectralFlow`.
- **Section 7, equivalence of phases:** out of scope, since it concerns ground states in infinite
  volume.
