# How much success does one-copy filtering cost?

Take one two-qubit X-state and prescribe a minimum probability $q$ of
getting an output pair. The figure of merit is its overlap, conditional
on acceptance, with $\Phi^+=(|00\rangle+|11\rangle)/\sqrt{2}$.
We obtain the optimum for every $0<q\le1$. Two local diagonal filters
and an optional product-state replacement attain it, even against the
larger class of positive, trace-nonincreasing linear maps preserving the
PPT cone. Complete positivity of the competing map is unnecessary.

## Formula

In the even basis $(00,11)$ and odd basis $(01,10)$ write the two blocks as

$$
D=\begin{pmatrix}a&k\\ k&b\end{pmatrix},\qquad
N=\begin{pmatrix}c&z\\ \bar z&d\end{pmatrix}.
$$

Assume $a\ge b\ge0$, $c\ge d\ge0$, $a+b+c+d=1$, $k>0$ and
$|z|^2\le cd<k^2\le ab$. These are the canonical conventions in
[`XState.Data`](../../QICLean/Channel/Entanglement/Filtering/XState.lean).
The signs and order can be arranged on entangled X-states using
local bit flips, local phases and exchange of party names. The Lean
statements take these conventions as hypotheses. The secondary
coherence $z$ drops out of the entire curve.

Define $r=\max(y,\sqrt{b/a})$ and $u=\max(y,\sqrt{d/c})$ with $d/c=0$
when $c=0$. Set

$$
\begin{aligned}
A(y)&=2ary-(ar^2-b), & B(y)&=2cuy-(cu^2-d),\\
p(y)&=A(y)+B(y), & E(y)&=2ky-B(y).
\end{aligned}
$$

Let $y_*=1$ for $c\le k$, and $y_*=k/c$ otherwise.
There is a unique $0<y\le y_*$ solving $p(y)=\min(q,p(y_*))$.
The exact answer is

$$
\boxed{ F_{\max}(\Pr[\mathrm{accept}]\ge q)=\frac12+\frac{E(y)}{2q}. }
$$

The solution uses only a piecewise quadratic inversion. At $q=1$
this reads $(a+b+2k)/2$ for $c\le k$ and
$(1+k^2/c-d)/2$ for $c>k$.

## Matching construction and converse

Choose local passing Kraus operators with diagonals
$(\sqrt{ru},1)$ and $(\sqrt{y/u},\sqrt{y/r})$.
Their complementary diagonal tests complete local instruments.
Keep the pair when both pass. On any other record, accept a fresh
$|00\rangle$ with probability $(q-p(y))/(1-p(y))$ if $q>p(y)$,
and reject otherwise. Each coherence on joint passage is multiplied
by $y$. The passing mass is $p(y)$ and its excess Bell overlap
$J=2\operatorname{Tr}(\Phi^+\rho_{\rm out})-\operatorname{Tr}\rho_{\rm out}$
is $E(y)$, where $\Phi^+$ in the trace denotes the projector.
Replacement increases the mass to $q$ without changing $J$.

The key upper bound is a certificate for arbitrary two-qubit inputs
$H$. Write $m$ for trace and let $T$ be an allowed event. Whenever
$t\ge0$, $U,V\ge0$, $H+U\pm S\ge0$ and $H-tS+(1+t)V$ is positive
and PPT,

$$
J(TH)-t m(TH)\le t m(U)+(1+t)m(V).
$$

Indeed $|J|\le m$ on positive outputs and $J\le0$ on PPT outputs.
The two signs give $J(TS)\le m(TH)+m(U)$. Apply the PPT test to
the residual and use $J(TV)\ge-m(V)$.

For $H=D+N$, choose $S=D(k/r,kr,ar)-N$,
$U=(ar^2-b)|11\rangle\langle11|$, $V=(cu^2-d)|10\rangle\langle10|$
and $t=(k-cu)/(ar+cu)$. The residual is on the PPT boundary.
The certificate reads $J(TH)-tm(TH)\le E(y)-tp(y)$, with a
nonnegative intercept. This proves the conditional bound even for
events succeeding more often. When $y_*<1$ the final line is
horizontal in mass versus excess.

## Prior work and scope

- [Verstraete, Dehaene and De Moor (2001)](https://arxiv.org/abs/quant-ph/0011111)
  analyze single-copy filtering and limiting normal forms.
- [Verstraete and Verschelde (2003), Theorem 2](https://arxiv.org/abs/quant-ph/0303007)
  give the optimal deterministic protocol for arbitrary two-qubit
  inputs via a semidefinite program. Here $q=1$ is just one endpoint.
- [Rozpędek et al. (2018), Eq. (42), Figs. 6–7 and Appendix B.2](https://arxiv.org/pdf/1803.10111#page=11)
  compare modified filtering with numerical PPT bounds for the R state
  with Bell weights $0.8$ and $0.4$. This special family has
  $a=b=k$, $d=z=0$. The filter and randomized replacement are known
  in that setting. The result here gives a matching analytic
  certificate for all the oriented inputs above, including unequal
  even populations, two nonzero odd populations and arbitrary
  secondary coherence. No exhaustive priority claim is made.

The theorem concerns one copy, a two-qubit output, and conditional
overlap with a fixed Bell projector. It does not address arbitrary
non-X inputs or collective distillation.

## Lean entry points

Import `QICLean` and open `QuantumInfo.XState`.

- [`Allowed.support` and `Data.support`](../../QICLean/Channel/Entanglement/Filtering/TradeoffBound.lean)
  prove the general certificate and its explicit realization.
- [`Data.prob_range`, `Data.fidelity_bound` and `Data.global_bound`](../../QICLean/Channel/Entanglement/Filtering/OptimalFilter.lean)
  give the inversion and the two upper bounds.
- [`Protocol.map_eq`, `Data.filter_performance`, `Data.attain_global` and `Data.optimal`](../../QICLean/Channel/Entanglement/Filtering/Protocol.lean)
  prove the subchannel on arbitrary inputs, exact performance and
  optimality at every prescribed probability.
