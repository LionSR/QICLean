# Exact entanglement distribution with a catalyst

Let a finite undirected multigraph carry one maximally entangled pair of
positive integer dimension $d_e$ on each edge. Fix distinct terminals
$s,t$. Write $x$ for the joint network ket and $y$ for a maximally
entangled pair on $s,t$ of dimension

$$
M=\min_{S\ni s,\ t\notin S}\prod_{e\in\partial S}d_e.
$$

**One copy suffices with a pure multipartite catalyst.** There is a
finite-dimensional normalized ket $c$ on the parties and a deterministic
finite-round LOCC circuit implementing
$x\otimes c\longrightarrow y\otimes c$. The output is a product. The
catalyst is returned exactly. The [operational theorem](../../QICLean/Circuit/Model/NetworkCatalysis.lean)
is `QuantumCircuit.PairNetwork.catalytic`.

**This is the maximum, even on postselected success.** In
`QuantumCircuit.PairNetwork.catalytic_maximal` the class allowed
for the converse includes arbitrary finite mixed catalysts $\sigma$,
any success probability $p>0$, and the closure of trace-nonincreasing
product Kraus operations on the fixed input and output systems.
Only the successful output is specified, as
$p|y\rangle\langle y|\otimes\sigma$. There is no return
requirement on the other outcomes.

The distinction between resource classes matters already for two
relays. Take crossed arms $3k,2k$ and a central pair of dimension
two. The cut allows $M=6k^2$. With arbitrary independent pure loans
on all six links, the [exact success bound](relay-dimension-gap.md)
is $p\le575/576$, even if the loans may be consumed on failed records.
Here a single multipartite pure loan allows **$p=1$**, for every
$k\ge1$. The two theorems use different encodings of the four parties.
The comparison identifies the halves of the same physical edges,
removes one-dimensional registers and permits local basis changes.
There is no claim that a GHZ state alone suffices.

## Construction and size

Take any positive $j$ at which the [exact power theorem](exact-network-powers.md)
gives the full terminal dimension $M^j$. Such $j$ include every
sufficiently large integer. Grouping the $j$ symbols on each edge
is a local change of basis. It gives
$x^{\otimes j}\longrightarrow y^{\otimes j}$ exactly. Use the catalyst

$$
c=\frac1{\sqrt{j}}\bigoplus_{i=0}^{j-1}
    x^{\otimes(j-1-i)}\otimes y^{\otimes i}.
$$

The sum is coherent, with the same orthogonal label at every party.
If the local dimensions of $x,y$ are $a,b$, respectively, the local
dimension of $c$ in this construction is

$$
\sum_{i=0}^{j-1}a^i b^{j-1-i}
=
\begin{cases}
(a^j-b^j)/(a-b),&a\ne b,\\
j a^{j-1},&a=b .
\end{cases}
$$

[The Lean proof](../../QICLean/Circuit/Model/PureCatalysis.lean)
checks the sum formula, normalization, and the entire conversion.
On the $i=0$ sector of $x\otimes c$, perform the power conversion.
That supplies the $i=j-1$ sector of $y\otimes c$. On the remaining
sectors hand out one $y$ and store the incoming $x$, shifting the
sector label down by one. Only local permutations are needed there.

The classical record must not reveal which sector was used.
[The controlled protocol](../../QICLean/Circuit/Model/CoherentBypass.lean)
orders simultaneous local instruments one by one. For active
unnormalized vector $v$ and next Kraus family $(K_i)$, use the
operators $\|K_i v\| I/\|v\|$ on the idle space when $\|v\|>0$.
At a zero-weight history choose a fixed report. At a leaf one
local phase gate makes the two amplitudes coincide. Thus each
complete record has one common scalar across all sectors.
This argument handles arbitrary preexisting entanglement in the
idle sectors. Independent sampling of the local marginals in a
parallel measurement would generally get the joint distribution
wrong.

## Why an arbitrary mixed loan cancels

Fix a cut $S$. Write $r_S$ for pure Schmidt rank and $q_S$ for the
smallest maximal rank in a finite pure ensemble of a positive
operator. The [cut argument](../../QICLean/Circuit/Model/CatalyticCut.lean)
uses the identity

$$
q_S(|x\rangle\langle x|\otimes\sigma)=r_S(x)\,q_S(\sigma).
$$

One inequality follows by tensoring the ensemble. For the other,
every ensemble of a state with a pure factor has that factor in
each nonzero term. This follows from the vanishing of the sum of
squared errors in any direction orthogonal to the pure vector.
The remaining factors form an ensemble of $\sigma$. Thus one can
cancel $q_S(\sigma)>0$ after applying the product operators. In
particular each separating cut has
$m\le r_S(x)=\prod_{e\in\partial S}d_e$ for a terminal pair of
dimension $m$.

This uses the standard [Schmidt number](https://arxiv.org/pdf/quant-ph/9911117)
and its pure-factor identity. Multiplicativity for two mixed factors
would be false, as shown by [Yue and Chitambar](https://arxiv.org/pdf/1808.10516).
The argument concerns a pure target. It gives no continuity bound
as catalyst dimensions grow or the success probability goes to zero.

## Earlier work and limits

* [Duan, Feng, Li and Ying, Theorem 1](https://www.cs.jhu.edu/~lixints/mlocc.pdf)
  give the direct-sum construction for bipartite pure-state
  transformations. [Chen et al., Theorem 10](https://arxiv.org/pdf/1003.3059)
  treat stochastic multipartite conversions. [Jensen and Vrana,
  Proposition 2.14](https://arxiv.org/pdf/1807.05130) prove compatibility
  of pure LOCC transformations with direct sums. The construction
  and this compatibility are prior techniques.
* The [network capacity result of Cui, Ji, Yu and Zeng](https://arxiv.org/pdf/1602.00401)
  concerns unassisted networks and asymptotic rates. A limiting rate
  alone does not give a finite block attaining $M^j$, which the
  catalyst construction requires. The network application uses the
  exact power result, together with the independent-pair obstruction
  for the comparison above. No exhaustive priority claim is made.
* The catalyst may depend on the graph, dimensions and terminals.
  The displayed dimension is for this protocol. We have no matching
  lower bound on the smallest catalyst. A resource theory allowing
  only independent entangled pairs cannot assume free preparation
  of this multipartite state.
