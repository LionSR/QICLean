# Full Schmidt number from the singlet fractions of independent pairs

Each letter is a bipartite state $\rho_i$ of local dimension
$d_i\ge2$, singlet projector $P_i$ onto the normalized maximally
entangled vector, and singlet fraction $F_i=\operatorname{Tr}(P_i\rho_i)$.
Let $D=\prod_i d_i$. The bipartition collects all of the first party's
systems against all of the second party's systems.

## A finite-copy test

If $1/d_i\le F_i\le1$, then

$$
S=\prod_i\left(1+\sqrt{\frac{(d_i-1)(1-F_i)}{F_i}}\right)<2
\quad\Longrightarrow\quad
\operatorname{SN}\left(\bigotimes_i\rho_i\right)=D.
$$

The [theorem](../../QICLean/Channel/Entanglement/SingletProduct.lean)
allows perfect letters, different local dimensions and arbitrary
independent input states. For identical pairs this condition reads

$$
F>\frac{1}{1+(2^{1/n}-1)^2/(d-1)}.
$$

Compare the ordinary singlet test $d^nF^n>d^n-1$. For fixed $d$
its allowed noise $1-F$ is asymptotic to $d^{-n}/n$. The new
sufficient condition allows noise asymptotic to
$(\ln 2)^2/((d-1)n^2)$. These asymptotic comparisons follow by
expansion of the displayed finite formulas.

## A two-copy discrepancy

[Terhal and Horodecki, arXiv version, p. 3 after Eq. (16) and Fig. 1](https://arxiv.org/pdf/quant-ph/9911117#page=3)
report numerical evidence for Schmidt number three for two copies of
the two-qubit isotropic state at $F=\sqrt{3}/2$. In their convention

$$
\rho_F=FP+(1-F)(I-P)/3.
$$

At this point $4F^2=3$, so the ordinary lower bound gives three.
But $F\ge25/29$ implies $S\le(1+2/5)^2=49/25<2$. Therefore
**the Schmidt number is four**. This addresses the numerical
suggestion. It leaves intact the proven example of Schmidt number
two at $F=1/\sqrt{2}$. The
[Lean result](../../QICLean/Channel/Entanglement/IsotropicProduct.lean)
uses the library's two-qubit state and party-major tensor power
directly, with an arbitrary numbering of each party's two-qubit basis.
No priority claim is intended.

## Why the test works

Take $0<t_i\le1$ and set

$$
B=\bigotimes_i[t_iI+(1-t_i)P_i],\qquad
C=\bigotimes_i[I-P_i+t_iP_i],\qquad
v=\prod_i t_i,\qquad s=\prod_i[1+(d_i-1)t_i].
$$

Thus $CB=vI$ and $BE=E$ for $E=\operatorname{vec}(I_D)$.
A vector $x$ of Schmidt rank less than $D$ has a unit right null
vector $u$ for its coefficient matrix. Write $W=\operatorname{vec}(uu^*)$.
Then $\langle W,x\rangle=0$. Every absolute row sum of the partial
transpose of $B$ is $s/D$, by multiplication of the local sums.
Consequently $\langle W,BW\rangle\le s/D$, also obtained directly
by $2|u_i u_j u_k u_l|\le|u_i u_l|^2+|u_j u_k|^2$.

Set $z=sE-DBW$. Since $Cz=v(sE-DW)$, Cauchy–Schwarz gives

$$
s^2v^2|\langle E,x\rangle|^2
\le\langle z,Cz\rangle\langle x,Cx\rangle
\le svD(s-1)\langle x,Cx\rangle.
$$

This [linear bound](../../QICLean/Channel/Entanglement/FullDimension.lean)
sums over any deficient-rank ensemble, even for correlated inputs.
For the product state it yields

$$
s\prod_i t_i F_i \le (s-1)\prod_i(1-F_i+t_i F_i).
$$

Take $t_i=\sqrt{(1-F_i)/((d_i-1)F_i)}$ or any larger value
up to one. The right side is at most $(s-1)s\prod_i t_i F_i$,
forcing $s\ge2$. If a fraction is one, take the positive parameters
down to their specified values by continuity.

Independence is used only to factor the measured singlet statistics.
The test does not determine every intermediate Schmidt number.

## The threshold is sharp for dephasing

For the [dephased pairs](zero-error-dephasing.md) with retained
coherence $p_i$, the singlet fraction is $F_i=(1+(d_i-1)p_i)/d_i$.
The criterion $S<2$ is [necessary and sufficient](../../QICLean/Channel/Entanglement/DephasingThreshold.lean)
for full Schmidt number, including unequal alphabet sizes. For two
identical dephased qubits it gives the missing rank-three test
$K\le3\iff 2p^2\le1$. Together with the exact tests at budgets
$1,2,4$ this determines the two-copy answer.

For achievability, use a flat Fourier eigenbasis $U$ of the
single-party coherence matrix. The square roots $a_j$ of its
product eigenvalues obey $\sum a_j=S\max a_j$. If $S\ge2$,
choose phases $z_j$ with $|z_j|=a_j$ and $\sum z_j=0$.
Then $B=U\operatorname{diag}(z_j)U^*$ has zero diagonal, and
$BB^*$ is the desired coherence matrix. Each column of $B$ uses
at most $D-1$ words. The [construction](../../QICLean/Channel/Entanglement/OmittedWord.lean)
works even when some lengths vanish.

The polygon condition and its connection to exclusion have prior
art. [Johnston, Moein, Pereira and Plosker](https://arxiv.org/abs/2205.05110)
studied absolute incoherence. [Johnston, Russo and Sikora,
Theorems 3.2 and 5.2](https://arxiv.org/pdf/2311.17047) give a
Gram-matrix characterization and a spectral sufficient condition,
exact for circulant sets. For identical binary letters compare
[Bandyopadhyay, Jain, Oppenheim and Perry](https://arxiv.org/pdf/1306.4683)
on optimal state exclusion in the PBR game. The flat-basis step
serves as a constructive ingredient. The null-vector witness works
without assuming maximally correlated support.

## Isotropic pairs attain the same full-dimension threshold

The [isotropic converse](../../QICLean/Channel/Entanglement/MatchedBases.lean)
holds for unequal dimensions. For $F_i\ge1/d_i$, the product has
Schmidt number below $D$ exactly when $S\ge2$. For lower fractions
replace $F_i$ by $1/d_i$ in this formula. Such a pair is separable
and may be removed or replaced without cost.

For two identical qubit pairs this yields the entire staircase.

| Singlet fraction $F$ | Schmidt number of two copies |
| --- | --- |
| $0\le F\le1/2$ | 1 |
| $1/2<F\le1/\sqrt2$ | 2 |
| $1/\sqrt2<F\le(1+1/\sqrt2)/2$ | 3 |
| $(1+1/\sqrt2)/2<F\le1$ | 4 |

In particular the threshold for four is about $0.853553$, below
the $0.866025$ obtained by testing only the global singlet.

Here is the conversion. Let $\Delta=\sum_j|jj\rangle\langle jj|$.
Use the original basis with probability $1/(d+1)$ and otherwise
a flat Fourier matrix followed by independent uniform fourth roots
of unity on the diagonal. The parties apply $V$ and $\overline V$
using the same random record. Every branch fixes $P$.
Averaging the phases retains an entry $(ij,kl)$ only if
$(i=j,k=l)$ or $(i=k,j=l)$. Thus the flat part sends $\Delta$
to $(I+dP-\Delta)/d$, and the whole operation sends it to
$(I+dP)/(d+1)$. Consequently

$$
g\Delta+(F-g)P\ \longmapsto\ FP+\frac{1-F}{d^2-1}(I-P),
\qquad g=\frac{1-F}{d-1}.
$$

The [product operation](../../QICLean/Channel/Entanglement/IndependentOperations.lean)
uses a finite record at every letter. No assumption that $d$ is a
prime power is needed.

## Zero-error rate for isotropic states

Let $K$ be the Schmidt number of a product of isotropic pairs and
$T=\prod_i\max(1,d_iF_i)$. We have $K\ge T$ by replacing every
letter below the separability threshold by a free letter on it, then
testing the global singlet. For a common $d$, the
[exact budget and rate](../../QICLean/Channel/Entanglement/IsotropicCost.lean)
are

$$
K\le d^r\ \Longleftrightarrow\ T\le d^r,\qquad T\le K<dT,
\qquad
\lim_{n\to\infty}\frac{\log_2\operatorname{SN}(\rho_F^{\otimes n})}{n}
=\log_2\max(1,dF).
$$

The upper bound uses the dephased letters with retention
$p_i=(\max(1,dF_i)-1)/(d-1)$ followed by the finite conversion
or free preparation. Rounding occurs once for the entire block.
For example, at $d=2,F=0.8$, paying the single-copy cost
separately gives one bit per pair. The exact rate is
$\log_2 1.6\approx0.678072$ bits per pair.

This computes the quantity in [Terhal and Horodecki, Eq. (17)](https://arxiv.org/pdf/quant-ph/9911117#page=4)
on the isotropic family. Their Theorem 2 gives the single-copy
Schmidt number and their two-copy construction exhibits
nonadditivity. The limit here requires exact preparation for
every finite block. [Fang, arXiv:2610.00187](https://arxiv.org/abs/2610.00187)
studies entanglement of formation and entanglement cost with
asymptotically vanishing error. The operational criteria differ
even for a single noisy qubit family.
