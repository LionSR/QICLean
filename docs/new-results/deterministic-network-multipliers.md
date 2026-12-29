# Deterministic transmission at every large common multiplier

Fix a finite undirected multigraph with distinct terminals $s,t$ and
positive integer edge dimensions $d_e$. Replace **every** $d_e$ by
$kd_e$, and write $M(k)$ for the smallest product of crossing dimensions
over $s$–$t$ cuts. Use one sender, one joint receiver and free classical
reports.

The [rank result](uniform-network-multipliers.md) gives at least one
full-rank branch for each sufficiently large $k$. The stronger target
is a procedure in which **all** branches transmit the entire quantum
register and preserve all relative phases. The construction below gives

$$
\exists k_0\quad\forall k\ge k_0,\qquad
\sum_j (U_j^*K_j\otimes I)\rho(U_j^*K_j\otimes I)^*=\rho
\quad\text{on }\mathbb C^{M(k)}\otimes\mathcal H_{\rm ref}.
$$

Here $K_j$ is a branch before the final correction, $U_j$ is a
receiver unitary and the reference is any finite system.
[QuantumCircuit.Coherent.eventually_delivers](../../QICLean/Circuit/Model/UniformDelivery.lean)
verifies this in the [conditional register model](../../QICLean/Circuit/Model/CoherentRoute.lean).
The stronger [QuantumCircuit.PairNetwork.eventually_creates](../../QICLean/Circuit/Model/NetworkLOCC.lean)
constructs a channel satisfying QICLean's `IsFiniteRoundLOCC` on
ordinary edge pairs. For each sufficiently large $k$ it produces

$$
\bigotimes_e |\Omega_{kd_e}\rangle_{u_ev_e}
\ \xrightarrow{\ \mathrm{LOCC}\ }\ |\Omega_{M(k)}\rangle_{st},
\qquad
|\Omega_a\rangle=\frac1{\sqrt a}\sum_{i=1}^a |i,i\rangle .
$$

Thus **all** branches succeed at the full dimension. The circuit
also implements coherent transmission of arbitrary input labels by
`QuantumCircuit.Coherent.Network.sends`.

## All output states

The same threshold works **simultaneously** for every finite output
dimension $a$ at $t$ and $b$ at $s$. If $\mathcal O_{a,b}$ is the set of
outputs of finite-round local protocols, then
[QuantumCircuit.PairNetwork.eventually_outputs](../../QICLean/Circuit/Model/NetworkOutputs.lean)
gives the exact set

$$
\mathcal O_{a,b}(kd)
=\{\rho:\operatorname{Tr}\rho=1,\quad
\operatorname{SN}(\rho)\le M(k)\}.
$$

A Schmidt-number bound means that $\rho$ is a sum of projectors
onto possibly unnormalized vectors of the specified maximum Schmidt
rank. It includes positivity. This set is compact, so taking limits
of protocols adds no states here. The proof compresses each pure
component into the transmitted alphabet and uses one local random
choice followed by a classical report for mixtures.

For **any** dimensions on the edges, let $R_1$ be the maximal rank
of the open contraction with independent tensors. Every output and
every limit of outputs has Schmidt number at most $R_1$.
For a target pair of dimension $a$, write $F$ for the overlap
$\langle\Omega_a|\rho|\Omega_a\rangle$. The
[converse](../../QICLean/Circuit/Model/NetworkCut.lean) gives

$$
aF\le R_1\le M,\qquad
Q_1(kd)=R_1(kd)=M(k)\quad(k\ge k_0).
$$

Here $Q_1$ is deterministic pair dimension. The equality and
output-set result use the network construction. The underlying
single-pair facts are established. See
[Terhal and Horodecki, Proposition 1 and Lemma 1](https://arxiv.org/pdf/quant-ph/9911117)
for Schmidt-number monotonicity and the overlap bound, and
[Yue and Chitambar, equations (1) and (2)](https://arxiv.org/pdf/1808.10516)
for the operational meaning of Schmidt number.

## All channels in one direction

Let $J(\Phi)$ denote the normalized Choi matrix of a map from
an input at $s$ to an output at $t$. The exact network test is

$$
\Phi\text{ realizable on }kd
\iff \Phi\text{ is a channel and }
\operatorname{SN}(J(\Phi))\le M(k),\qquad k\ge k_0.
$$

[QuantumCircuit.PairNetwork.eventually_channels](../../QICLean/Circuit/Model/NetworkChannels.lean)
quantifies over all finite input and output dimensions after choosing
the threshold. The test covers rectangular channels. Realization
requires one physical LOCC map on the encoded input and the original
pairs, with equality on every matrix unit. This determines its action
with an arbitrary reference.

For the upper bound, read each local operator at the source with its
input leg moved to the output. This converts the effective Kraus
operator into a state coefficient matrix, still factoring through the
open tensor. For the construction, reshape a decomposition of $J(\Phi)$
into Kraus operators $K_i$ of rank at most $M(k)$. Write
$K_i=U_i X_i$ with $U_i$ isometric and $X_i^*X_i=K_i^*K_i$.
Apply the complete instrument $X_i$ at the source, transmit its
output and apply $U_i$ at the receiver using the report. This is the
single-link mechanism of [Namiki, Theorem and Table I](https://arxiv.org/pdf/1307.2727)
with the full network transmission replacing the direct pair.
The rank condition bounds the rank of each operator in a suitable
decomposition. The number of outcomes may be arbitrarily large.

## The obstacle

[Yu, Theorem 5 and Corollary 1](https://arxiv.org/pdf/2110.00905v1)
give maximal **rank** on an infinite subsequence and convergence
of the rank ratio. [Cui, Ji, Yu and Zeng, Conjecture 11](https://arxiv.org/pdf/1602.00401)
ask for rank equality on every sufficiently large integer. Their
Definition 1 instead concerns the dimension $Q_1$ of a maximally
entangled pair created deterministically by LOCC. A full-rank
postselection need not give $Q_1=M$.
[Crossed arms with a fixed bridge](relay-dimension-gap.md) show
a strict loss even when the maximal rank is the cut.

In the common-multiplier problem a large letter can be split into
two summands to account for integer remainders. The wires needed in
one summand may be missing in the other. A measurement whose report
probabilities depend on this choice can decohere the data.
The key is to close *the same walks* in both cases using Bell rows
of equal trace modulus.

## Construction

**Partition the dimension.** Eventually $M(k)=mk^c$. The
[flow decomposition](../../QICLean/Algebra/DimensionFlow/Scaling.lean)
and [trail extraction](../../QICLean/Algebra/DimensionFlow/Strands.lean)
give $c$ edge-disjoint trails from $s$ to $t$ and constant register
sizes $p_e,q_e$ in the forward and reverse directions balancing a
transfer of size $m$. Each active edge satisfies $p_e<d_eq_e$ or
$p_e=d_e,\ q_e=1$. Set $P=\prod_e q_e$. For $k>P$ take
$k=K+R$ with $P\mid K$ and $1\le R\le P$. The
[partition bound](../../QICLean/Algebra/DimensionFlow/Multipliers.lean)
holds, for example, if $k\ge p_ePq_e^2$ on every edge. Its two costs are

$$
p_e(K/q_e+Rq_e)\le kd_e\quad\text{on a trail},\qquad
p_eq_e\le kd_e\quad\text{elsewhere}.
$$

**Use the remainders coherently.** The source has $m$ levels and
$c$ letters $\mathbb C^K\oplus\mathbb C^R$. One bit per trail
labels the choice of summand. It is a quantum control. In the
$R$ summand simply pass the letter and retain both constant registers.
In the $K$ summand reserve a distinct factor $q_e$ of the letter
for each edge $e$ of that trail. Send that factor to the tail of $e$
and collect its replacement at the head. Thus each factor traverses
every edge except its own. The letter costs only $K/q_e$ on $e$.
The reverse register on $e$ is now replaced by a local input at its
tail and a local output at its head. The [schedule](../../QICLean/Circuit/Model/Carrier.lean)
makes these choices using only the flags at each vertex.

**Handle all cycles.** Treat the transfer of size $m$ as an additional
reverse edge always replaced by the input at $s$ and output at $t$.
Multiplicative balance lets us [decompose into closed walks](../../QICLean/Algebra/DimensionFlow/Circulation.lean)
of prime dimensions. Prepare a local maximally entangled pair of
dimension $p$ at the base. Take one half around the walk. At a
replaced step the current register becomes the output at one end
and a fresh local input at the other end takes over. Measure the
returning register against the stored half with a
[Bell basis](../../QICLean/Channel/Entanglement/Repeater/FlatBell.lean)
whose matrices satisfy $|\operatorname{Tr}V_j|=1$. In odd prime
dimension use affine reflections with one fixed point and Weyl phases.
There is also an explicit qubit basis.

Without exchanges the branch is $\operatorname{Tr}(V_j)/p$.
With exchanges it is a permutation of the data slots with one
unitary inserted, times $1/p$. In both cases it is
[unitary after the same rescaling](../../QICLean/Channel/Entanglement/Repeater/ClosedWire.lean).
This permits superpositions even when a cycle survives in some
sectors and disappears in others.

**Correct jointly.** Every [program](../../QICLean/Circuit/Model/SectorProgram.lean)
has a finite record set $J$ and matrices $\gamma\bigoplus_z U_{j,z}$
with $|J||\gamma|^2=1$. Keep a complete sector label at $t$. Erase
the other copies by local sign-basis measurements. Each erased bit
contributes $(-1)^{rx}/\sqrt 2$, with $r$ the report and $x$ the bit.
Include these phases in $U_j$ and apply its adjoint at $t$.
No report leaks the sector, even on a reference-entangled input.

## From shared pairs to conditional registers

The [finite-round LOCC rules](../../QICLean/Circuit/Model/PureLOCC.lean)
use a single adaptive circuit with one scalar per branch, independent
of all input labels. Both link operations below are verified in
[ConditionalLink.lean](../../QICLean/Circuit/Model/ConditionalLink.lean).
The [walk implementation](../../QICLean/Circuit/Model/WalkLOCC.lean)
and [program implementation](../../QICLean/Circuit/Model/ProgramLOCC.lean)
verify all data operations once these controls and pairs are available.
[NetworkSetup.lean](../../QICLean/Circuit/Model/NetworkSetup.lean)
distributes the controls from the initial network.
[NetworkLOCC.lean](../../QICLean/Circuit/Model/NetworkLOCC.lean)
proves coherent collection, unitary recovery and exact pair creation.

1. On an edge divide the available $d=kd_e$ levels into orthogonal
   positions indexed by $(b,j)$ with $j\in H_b$, $|H_b|=h_b$.
   The cost bound gives an injection $\iota$ from their disjoint
   union into the cyclic group of size $d$. At the tail use the
   instrument with rows
   $M_r^b(j,x)=h_b^{-1/2}\mathbf 1_{\{r+\iota(b,j)=x\}}$,
   retaining the control. For fixed $j,x$ exactly one shift $r$
   contributes, proving completeness. On a shared maximally entangled
   pair, report $r$ leaves the receiver with basis positions
   $r+\iota(b,j)$. A local relabelling therefore gives both endpoints
   the bit and a normalized pair of size $h_b$, with common amplitude
   $1/\sqrt d$. Proceed along each trail in order. Unused edges
   require a single summand. The receiver can keep a copy of each
   trail bit from its last edge.
2. Split each such pair locally into the factors required by the
   program. Each factor can teleport data in either direction. To
   teleport sizes $a_0,a_1$ use the common report set of size
   $a_0^2a_1^2$. In sector $b$ use the $a_b^2$ ordinary Bell rows
   and replicate each with factor $1/a_{1-b}$ over the unused
   label. Both endpoints have the control. After immediate correction
   every report gives amplitude $1/(a_0a_1)$ in both sectors, including
   the case of a trivial size. These are block-diagonal instruments
   retaining the control throughout. Their completeness follows
   separately in each local block.
3. Perform the walk measurements. The physical circuit uses a
   Fourier basis on each whole local symbol to erase redundant
   information. The sink can compute every such symbol from its
   retained word and correct the product of the resulting phases.
   On the supported data this is equivalent to the sign erasure
   above up to the choice and normalization of reports. Apply the
   inverse of the reported unitary on the entire direct sum.
   Transmitting half of a locally prepared pair gives the stated
   deterministic transformation. The proof uses the equality of
   the branch amplitudes across words and trace preservation of
   the physical circuit.

For the sharper converse keep every classical outcome. A complete
branch is a product of local matrices. On the input edge pairs,
its output coefficient matrix factors as $UCL$ with $C$ the open
contraction of the interior vertices and $U,L$ the two terminal
matrices. Its Schmidt rank is therefore at most $R_1$. Sum the
branch projectors and use closedness of the trace-one states with
that Schmidt-number bound.

## Scope and related work

The threshold depends on the network. There is no claim of an
efficient implementation, an optimal threshold or a simultaneous
decoder at separated output sites. Scaling only selected edges
can fail as in the crossed-arm example. The [power result](exact-network-powers.md)
uses $d_e^j$ instead of $kd_e$.

Coherent control of network tasks, including measurements, is studied
by [Miguel-Ramiro, Pirker and Dür](https://www.nature.com/articles/s41534-021-00472-5).
The Bell ingredient is related to [mutually unbiased unitary bases](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.94.052328)
and [mutually unbiased maximally entangled bases](https://arxiv.org/abs/1609.02674).
Here only unbiasedness against the one unmodified maximally entangled
state is needed. The argument uses this to remove dependence on the
surviving cycles. The comparisons are relative to these sources and
do not establish publication priority.
