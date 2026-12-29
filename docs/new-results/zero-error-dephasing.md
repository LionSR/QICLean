# Zero-error cost of dephased letters and entangled pairs

For an alphabet of size $d\ge2$, let $J_d$ be the all-ones matrix and
$A_d(p)=(1-p)I_d+pJ_d$. Consider independent dephasing parameters
$p_i\in[0,1]$ and the states

$$
R=\frac{1}{d^n}\bigotimes_{i=1}^n A_d(p_i),\qquad
\widehat R=\sum_{x,y}R_{xy}|xx\rangle\langle yy|.
$$

The first is a noisy uniform superposition. The second is the
corresponding product of dephased maximally entangled pairs.

## Result

Write $K$ for the coherence number of $R$, equivalently the Schmidt
number of $\widehat R$. It is the least possible maximal support
size in a pure ensemble of $R$, or maximal Schmidt rank in a pure
ensemble of $\widehat R$. Put

$$
T=\prod_i \bigl[1+(d-1)p_i\bigr].
$$

For every nonnegative integer $r$ the
[finite-block criterion and rate](../../QICLean/Channel/Entanglement/DephasingCost.lean)
are

$$
\boxed{K\le d^r\ \Longleftrightarrow\ T\le d^r},\qquad
T\le K<dT.
$$

Thus exactly $\lceil\log_d T\rceil$ maximally coherent letters or
maximally entangled pairs of local size $d$ suffice for the respective
exact preparations, by the usual operational interpretations under
incoherent operations or LOCC. The Lean statements here concern the
ensemble numbers, and the equal-parameter entangled state is checked
against the library's party-major tensor power. In particular for
$p_i=p$,

$$
\boxed{\lim_{n\to\infty}\frac1n\log_2 K_n
       =\log_2(1+(d-1)p).}
$$

The limit is formalized for both numbers. No smoothing, discarded
low-probability sectors or auxiliary catalysts are used.

## Comparison with earlier bounds

[Yue and Chitambar](https://arxiv.org/pdf/1808.10516), Theorem 2 and
Eqs. (19), (21), (35) and (37) in the arXiv version, give for the qubit
family a lower bound $\log_2(1+p)$ and, for small $p>0$, an upper
bound $1/\lfloor1/\log_2(1+p)\rfloor$. They coincide at
$p=2^{1/j}-1$. Their Theorem 1 treats the constant-rank regime
$1<T\le2$. The formula here gives equality with the rate lower
bound on the whole interval $[0,1]$. For example $p=1/3$ gives
$0.415037\ldots$ bits per copy, improving the earlier upper bound
of $0.5$ to the lower bound. The proof works for every $d$ and
arbitrary, unequal $p_i$. It also gives the exact cost at any finite
block length when the resource comes in whole $d$-level units.

The finite-$n$ answer for unrestricted integer $K$ need not follow by
rounding $T$ up to the next integer. Only the power-of-$d$ decision
problem is solved by this argument. [Terhal and Horodecki](https://arxiv.org/pdf/quant-ph/9911117),
Eq. (17), introduced the asymptotic Schmidt characteristic as a
regularization. The embedding identity and the coherence lower bound
are standard. These comparisons refer to the cited statements and
do not establish priority over all later work.

## Proof by averaging equal partitions

The [two-letter identity](../../QICLean/Algebra/Combinatorics/Dephasing.lean)
is the key. Write $B=I_d\otimes J_d$ and $B'=J_d\otimes I_d$.
For the average over simultaneous permutations of rows and columns,

$$
(d+1)\overline B=dI_{d^2}+J_{d^2}.
$$

Indeed two distinct symbols land in the same group with probability
$(d-1)/(d^2-1)$. Expand the two-letter kernel as

$$
A_d(p)\otimes A_d(q)=a I+(1-p)qB+p(1-q)B'+bJ,
\qquad a=(1-p)(1-q),\quad b=pq.
$$

Replace $\min(b,a/d)(dI+J)$ by its average. Exactly one of the
identity and all-ones coefficients can remain positive. The product is
therefore a convex combination of simultaneous permutations of
$I_d\otimes A_d(1-a+db)$ for $a\ge db$, or of
$A_d(b-a/d)\otimes J_d$ otherwise. The row sum is unchanged.

The [product construction](../../QICLean/Algebra/Combinatorics/DephasingProduct.lean)
iterates this on the current partial letter and the next input. At
the end the product is a mixture of permutations of

$$
I_{d^g}\otimes A_d(t)\otimes J_{d^\ell},
\qquad g+\ell=n-1,\qquad T=d^\ell(1+(d-1)t).
$$

Expanding the last partial letter gives all-ones blocks of size
$d^\ell$ or $d^{\ell+1}$. The larger ones are only used if $t>0$.
Every nonzero block fits in the first power of $d$ at least $T$.
This gives a nonnegative ensemble of uniform superpositions of
subsets of the product basis. Finally, for any vector with at most
$k$ nonzero coordinates, $|\sum_x z_x|^2\le k\sum_x |z_x|^2$.
Summing over an arbitrary ensemble proves $K\ge T$. The
[coherence-number argument](../../QICLean/Channel/Entanglement/CoherenceNumber.lean)
also proves exact equality with Schmidt number after the embedding.

An additional [full-dimension threshold](full-schmidt-number.md)
gives $K\le d^n-1$ exactly. For two identical qubit letters this
fills in $K\le3\iff 2p^2\le1$.
