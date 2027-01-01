# Open Problems

This file lists conjectures and open problems of quantum information theory
whose statements use only the notions of this library, together with what the
library proves about each. It is an entry point for contributors: a problem
listed as open has no proof in the library, and, as far as the status column
records, none in the literature.

Problems on tensor networks and on specific many-body models are kept in the
companion file of TNLean, `docs/open_problems.md` there.

## How to read the status column

The survey dates from 19 December 2026. The PPT squared entry was updated on 30 December 2026 and the word length entry on 1 January 2027.

- **Open**: no proof or refutation is known to the maintainers.
- **Announced**: a proof or refutation has been made public and has not been
  checked here. The entry names the announcement.
- **Proved**: a Lean proof exists. The entry names the library and the
  declaration.

A status other than "proved" is a report about the literature, not a
mathematical claim of this repository. Correct an entry by a pull request
that cites the source.

## How to contribute

- A conjecture is stated once, as a definition `def XConjecture : Prop` whose
  docstring cites the passage of the source and records every identification
  between the source's definitions and the library's. It is settled by a
  theorem proving `XConjecture` or `¬ XConjecture`. No `sorry` and no `axiom`
  is used to state it.
- Statements follow the faithfulness rule of `CLAUDE.md`: no hypothesis absent
  from the source. Where the source leaves a degenerate case undecided, the
  choice is recorded by a note under `docs/paper-gaps/`.
- A question such as "which is the optimal bound" has no single formal
  statement. A contribution states the bound it proves and proves it.
- A result that rests on a finite computation is accepted when the kernel
  checks the computation: exact rational or algebraic data, checked by
  `decide`, `norm_num` or a verified checker, with no `native_decide`.
- A conjecture settled in a library that depends on this one stays stated
  here; the entry below names the downstream proof.

## Conjectures stated in the library

All are in `QICLean/Channel/Entanglement/Conjectures.lean`, namespace
`QuantumInfo`, and in the blueprint section on conjectures on positive
partial transposes.

| Declaration | Source | Status |
|---|---|---|
| `PPTSquaredConjecture` | M. Christandl; arXiv:1807.01266, Conjecture 1.1 | Refuted by `not_pptSquaredConjecture`. True for $d=3$. False for every $d\ge10$, even for channels fixed under both partial transposes. |
| `PPTSquaredCompositionConjecture` | arXiv:1807.01266, Conjecture 4.1 | Refuted here by `not_pptSquaredCompositionConjecture`, even for trace-preserving maps of dimensions $10\to6\to10$. |
| `PPTSchmidtNumberConjecture` | arXiv:1807.01266, Conjecture 2.1 | True for $d=2,3$. Proofs for $d=4$ announced (arXiv:2612.11228, arXiv:2612.24949). Open for $d\ge5$. |
| `NPTBoundEntanglementConjecture` | arXiv:quant-ph/9910026, Section II; arXiv:quant-ph/9910022 | Proved downstream, for the definition of undistillability of this library: `NPTEnt.exists_npt_undistillable_iff_three_le` in [NPTEnt](https://github.com/LionSR/NPTEnt), after I. Faisal, arXiv:2611.34921. NPTEnt is built against an earlier revision of this library. |
| `WernerQutritUndistillabilityConjecture` | arXiv:quant-ph/9910022, Section VI | Open. The states covered by arXiv:2611.34921 lie near the boundary of the states with positive partial transpose. |

The [proof](../QICLean/Channel/Entanglement/PPTSquaredRefutation.lean) uses
the integer matrices and exterior construction from [OpenAI's
dimension-ten example](https://github.com/openai/math). It checks
two finite-field factorizations and proves independence for every
selection by symmetry. A complementary-minor identity reduces each
product transition to a determinant. Only nineteen of the twenty
directions are needed. Theorem `exists_pptChannels_ten_six_ten` gives
a trace-preserving pair.

The library proves the two PPT squared statements equivalent, including
the restriction to trace-preserving maps. For a composition
$a\to b\to c$ that fails to break entanglement,
`QuantumInfo.exists_pptChannel_not_entanglementBreaking_square` gives a
trace-preserving counterexample in every dimension
$d\ge \max(a,c,b+\min(a,c))$. The proof uses only two sectors and also
handles singular maps. For $10\to6\to10$ this general reduction gives $16$.

[Correia's dimension-ten construction](https://doi.org/10.5281/zenodo.25113569)
folds the two maps into overlapping coordinates. The
[formal proof](../QICLean/Channel/Entanglement/TenDimensional.lean)
gives a channel on complex matrices with positive definite Choi matrix
fixed by both partial transposes. For every $d\ge10$ its powers are
entanglement breaking exactly from the third power onward.
`QuantumInfo.not_pptChannelSquare_of_ten_le` rules out the single-channel
conjecture in all those dimensions. The proof gives existence and does
not require rational coefficients.

At each fixed dimension and power, `QuantumInfo.pptPower_iff_strict_channels`
shows that the universal test can be restricted to positivity-improving
PPT channels. In particular the least counterexample dimension for the
square is independent of these extra requirements.

The library also proves `NPTBoundEntanglementConjecture` from
`WernerQutritUndistillabilityConjecture`.

## Open problems not yet stated

The notions needed are in the library unless the entry says otherwise.

| Problem | Source | Status |
|---|---|---|
| The least $d$ for which a completely positive and completely copositive map on $\mathcal{M}_d$ has a square that is not entanglement breaking | arXiv:1807.01266, Conjecture 1.1 | Open. Between $4$ and $10$ by the qutrit result and [the formalization of Correia's construction](../QICLean/Channel/Entanglement/TenDimensional.lean). |
| Undistillability of every two-qudit Werner state with non-positive partial transpose that is one-copy undistillable, for every $d\ge3$ | arXiv:quant-ph/9910026; arXiv:quant-ph/9910022 | Open. Two-copy undistillability of the whole range was announced in July 2026 (arXiv:2607.21367 and three independent manuscripts). |
| Whether a positive map that is neither completely positive nor completely copositive can have all its tensor powers positive | A. Müller-Hermes, D. Reeb, M. M. Wolf, arXiv:1502.05630 | Open. |
| Whether every absolutely PPT state on $\mathbb{C}^3\otimes\mathbb{C}^3$ is absolutely separable | S. Arunachalam, N. Johnston, V. Russo, arXiv:1405.5853 | Open. |
| The number of mutually unbiased bases in $\mathbb{C}^6$ | G. Zauner, 1999; open problem 13 of the IQOQI Vienna list | "At most three" announced with interval-arithmetic certificates (arXiv:2611.06917). The library has no definition of mutually unbiased bases. |
| The quantum PCP conjecture | D. Aharonov, I. Arad, T. Vidick, arXiv:1309.7495, Section 1.2 | Open. The library has no complexity classes. |

## Proved Wielandt thresholds

**Proved for all complex bond dimensions $D\ge2$.** The largest
injectivity index of a normal MPS is $D^2-D+1$. This answers
[Cirac, Garre-Rubio and Pérez-García, Question 3](https://arxiv.org/pdf/1903.09439#page=12).
TNLean proves the [exact maximum](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Examples/Wielandt/CompanionChannel.lean#L59).
The [audit and proof](audits/2027-01-01_normal_mps_injectivity.md) compare the
literal boundary map with the library definitions and check the matching
trace-preserving pair in QICLean.

Here primitivity includes irreducibility. The positivity-improving index
tests all nonzero positive semidefinite inputs. The word-span index tests
when the products of exactly the given length span the matrix algebra,
equivalently when the Choi matrix of the power is positive definite.

| Dimension | Optimal universal power for each test | Lean declarations in `Kraus` |
|---|---|---|
| 2 | 3 | `forall_wordSpan_eq_top_fin_two_iff` and `forall_isPositivityImproving_pow_fin_two_iff` |
| 3 | 7 | `forall_wordSpan_eq_top_fin_three_iff` and `forall_isPositivityImproving_pow_fin_three_iff` |

For every $D\ge2$, `Kraus.exists_rank_two_indices` gives a trace-preserving
example attaining $D^2-D+1$ for both indices. This is the exact maximum
for primitivity by [`isGreatest_positivityImprovingIndex`](../QICLean/Kraus/Wielandt/ExactLength/StrictPositivity.lean).
The older bound $2(D-1)^2$ quoted in the survey requires a
[Schwarz hypothesis](paper-gaps/cgp19_primitivity_schwarz.tex).

For [Shitov's exact word question](https://rxiv.org/pdf/2308.0028v1.pdf)
the field matters. The [TNLean matrix theorem](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Transfer/Primitivity/Growth/Companion.lean#L47)
assumes an algebraically closed field of characteristic zero. QICLean's
[general matrix bound](../QICLean/Kraus/Wielandt/ExactLength/Matrix.lean)
is $D^2-1$ over any field. Its [shorter proofs](../QICLean/Kraus/Wielandt/Inequality)
give $D^2-D+1$ for several special cases, including complex spans containing
a rank-one matrix or consisting entirely of singular matrices.

## Problems suited to a finite certificate

Each of the following reduces to a finite computation that the kernel can
check once the data are exact. The library has a reduction of invariant
matrices to blocks (`QICLean/Algebra/Matrix/InvariantBlocks.lean`) and a
Choi-certificate soundness bridge (`QICLean/Channel/Entanglement/ChoiCertificate.lean`).

1. A completely positive and completely copositive map on $\mathcal{M}_d$,
   $4\le d\le9$, whose square is not entanglement breaking, given by a
   rational Choi matrix and an entanglement witness.
2. Partial results towards `WernerQutritUndistillabilityConjecture`: one-copy
   and two-copy undistillability at $\beta=\tfrac12$, and undistillability
   for every number of copies on a larger interval of $\beta$ by exact
   certificates of the kind used in arXiv:2611.34921. NPTEnt covers
   $\beta\le 8/5551$.
3. A state on $\mathbb{C}^5\otimes\mathbb{C}^5$ with positive partial
   transpose and Schmidt number five, given by a rational matrix and a
   witness, which would refute `PPTSchmidtNumberConjecture`.

## Proved product-kernel criterion

In local dimensions $a,b>0$, any $a+b-1$ product vectors in the kernel
of a nonzero positive operator certify entanglement if the two lists of
local factors have full spark. The threshold is necessary for any such
criterion based only on the specified kernel vectors. See
`Matrix.not_isSeparable_of_product_kernel` and
`Matrix.productUnextendible_iff_separable_probe`. For $N$ probes the
sharp minimum number of detections in general position is
$\max(0,N+2-a-b)$. The minimum count and the optimal lower bound on the
summed expectation of a separable state both multiply under parallel
tests (`Matrix.productDistance_tensorTests`, `Matrix.productGap_tensorTests`).
The channel version is in [ProductChoi](../QICLean/Channel/Entanglement/ProductChoi.lean).
