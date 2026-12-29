# Exact entanglement cost for arbitrary two-qubit states

Let $P$ project onto $(|00\rangle+|11\rangle)/\sqrt{2}$.
For each normalized positive two-qubit state $A$ write
$A_{LR}=(L\otimes R)A(L\otimes R)^*$ and put

$$
f(A)=\max\left\{\frac12,\ \sup_{\operatorname{Tr}A_{LR}>0}
\frac{\operatorname{Tr}(P A_{LR})}{\operatorname{Tr} A_{LR}}\right\}.
$$

The filters are single $2\times 2$ matrices, with no uniform
lower bound on success. The supremum may be essential.

## From symmetric letters to every two-qubit state

For independent, possibly nonidentical pairs $A_1,\ldots,A_n$,
set $f_i=f(A_i)$, $T=\prod_i 2 f_i$ and
$K=\operatorname{SN}(\bigotimes_i A_i)$ in party-major order.
The [finite and asymptotic theorems](../../QICLean/Channel/Entanglement/QubitCost.lean)
give, for every nonnegative integer $r$,

$$
\begin{aligned}
K\le 2^r &\iff T\le 2^r, & T&\le K<2T,\\
K<2^n &\iff \prod_i \left(1+\sqrt{\frac{1-f_i}{f_i}}\right)\ge 2,\\
\lim_{n\to\infty}\frac{\log_2\operatorname{SN}(A^{\otimes n})}{n}
  &=\log_2(2f(A)).
\end{aligned}
$$

Thus the minimum number of perfect qubit pairs for exact
preparation is $\lceil\sum_i\log_2(2f_i)\rceil$. This uses
the usual deterministic formation criterion by Schmidt number.
The [earlier product tests](full-schmidt-number.md) gave both
directions for isotropic and dephased pairs and one-sided tests
for general pairs. Here neither symmetry nor full rank is required.
Neither statement addresses vanishing-error dilution.

In particular, two identical letters have $K\le3$ exactly when
$2(2f(A)-1)^2\le 1$. The transition values for $K=1,2,3,4$ are
$1/2$, $1/\sqrt{2}$ and $(1+1/\sqrt{2})/2$, with the lower cost
at each equality. For instance, $f(A)=\sqrt{3}/2$ requires $K=4$
even though $T=3$. A ceiling on the unrounded dimension alone
would give the wrong answer.

## Why the two bounds meet

Write $D_f$ for the dephased Bell pair with weights $(f,1-f)$
on $\Phi^+,\Phi^-$ and $I_f$ for the isotropic pair. The
[filtering lemma](../../QICLean/Channel/Entanglement/QubitFilters.lean)
and [preparation theorem](../../QICLean/Channel/Entanglement/QubitCanonicalCost.lean)
give

$$
D_{f(A)}\longrightarrow A \ \leadsto\ I_{f(A)}.
$$

The first arrow is an exact image under a finite sum of product
Kraus branches, without a trace constraint. The second means
closure of normalized images under the same class.
An exact image is implementable probabilistically after finite
rescaling. A limiting image can require success tending to zero.
Schmidt-number upper bounds pass through both arrows on independent
products, by branchwise rank and compactness of the trace-one
sublevel sets. Hence the agreement between the two endpoint
tests fixes the answer for every intermediate state.

For the right arrow use product filtering and finite isotropic
twirling. For the left arrow whiten an invertible marginal.
A singular qubit marginal already forces separability.
The resulting normalized Choi matrix reduces by invertible filters
to one of three forms. These also give a way to evaluate $f$
without optimizing over further filters.

* For a Bell mixture of weights $w$ use $\max(1/2,\max_j w_j)$.
  [Majorization and local Clifford permutations](../../QICLean/Channel/Entanglement/QubitBellPreparation.lean)
  prepare the target whenever $w_j\le f$ for every $j$.
* The non-diagonal form of parameter $0\le x\le1$ rescales to
  $D_g+|01\rangle\langle01|/3$ with $g=(1+x)/2$.
  Apply $\operatorname{diag}(t,1)\otimes\operatorname{diag}(1/t,1)$
  to replace $1/3$ by $t^2/3$. The filtered fraction is at least
  $g$ in the supremum. The reverse preparation simply adds the
  product term. The exact value is $g$.
* The singular representative is separable and contributes $1/2$.

The same proof yields an exact source comparison for $1/2\le f\le1$.

$$
D_f\longrightarrow A \quad\Longleftrightarrow\quad D_f\leadsto A
\quad\Longleftrightarrow\quad f(A)\le f.
$$

For the converse apply a limiting transformation independently
$t$ times. One obtains $(2f(A))^t<2(2f)^t$ for all $t$.

## Relation to earlier work and limitations

[Verstraete, Dehaene and De Moor](https://arxiv.org/abs/quant-ph/0011111)
study local filtering and limiting normal forms.
[Verstraete and Verschelde, Theorem 8](https://arxiv.org/pdf/quant-ph/0202124)
give the qubit-channel representatives, formalized in the
[existing classification](../../QICLean/Channel/LorentzNormalForm/QubitClassification.lean).
[Liang, Masanes and Doherty, Theorem 4 and Section IV](https://arxiv.org/pdf/0710.5350)
analyze Bell conversions and the exceptional form. The conversion
ideas here build on that literature. The cost proof needs only the
limiting forward arrow for quasi-distillation and the exact reverse
arrow. It makes no bidirectional positive-probability assumption.

[Terhal and Horodecki, Eq. (17)](https://arxiv.org/pdf/quant-ph/9911117)
introduce the asymptotic Schmidt characteristic.
[Yue and Chitambar](https://arxiv.org/abs/1808.10516) bound the
zero-error cost for dephased pairs. The result above combines
matched endpoint costs with filtering to cover all two-qubit inputs.
[Parentin and Ganardi](https://arxiv.org/abs/2612.27193) address
a different operational question allowing correlations with returned
catalysts. Here the input resource is a maximally entangled pair,
with no catalyst. The arbitrary integer value $K$ away from the
displayed thresholds remains open in general. The proof does not
compute the best probability of postselection, a success-conditioned
error bound, or a fidelity formula for arbitrary two-qubit inputs.
