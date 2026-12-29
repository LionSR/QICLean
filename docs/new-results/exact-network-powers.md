# Exact transmission on sufficiently large powers of a network

Consider a finite undirected network with a sender $s$ and receiver $t\ne s$.
Each labelled edge $e$ supplies a maximally entangled pair of positive integer
dimension $d_e$. Classical communication and local quantum operations are free.
Let $M$ be the minimum, over cuts separating the terminals, of the product of
the crossing dimensions. Write $Q_1(j)$ for the largest maximally entangled
dimension obtainable deterministically from $j$ parallel copies of the network.

**Comparison under the same assumptions.** Rounding each $d_e^j$ down to a
power of two and applying integral max-flow to the qubit counts gives
$2^{-|E|}M^j\le Q_1(j)\le M^j$. This suffices for regularisation.
The result here removes all loss in dimension beyond a finite threshold,

$$
\exists j_0\ \forall j\ge j_0,\qquad Q_1(j)=M^j .
$$

It gives the identity channel on that whole input space, also for inputs
entangled with another system. Neither the dimension threshold nor the
number of communication steps is optimised. No common prime base is required.
The threshold can depend on the entire network.

## What the formal result says

[Exact delivery](../../QICLean/Circuit/Model/MessageRecovery.lean) is the
theorem `QuantumCircuit.MessagePassing.eventually_delivers`.
It uses the library's finite Kraus circuits. Fix any direction for each edge.
Each intersite gate is given by a local isometry at the tail, one ideal quantum
message, and a complete instrument at the head. The product of all message
dimensions on edge $e$ is bounded by $d_e^j$. The schedule and all these
operations can be chosen before any reports are received. Only the final
unitary at $t$ depends on the reports. The reference system has arbitrary
finite dimension. The theorem quantifies over all input operators.

The [pair-network theorem](../../QICLean/Circuit/Model/NetworkLOCC.lean)
`QuantumCircuit.PairNetwork.eventually_transmits_power` implements this
alphabet with ordinary shared pairs by finite-round LOCC. A fixed
dimension exchange is a sector-independent operation in the
[coherent compiler](../../QICLean/Circuit/Model/ProgramLOCC.lean).
Here the sector is unique. The sender writes its output register
and the message, teleports the message, then the other party
performs the instrument above. Classical reports are free throughout,
including intermediate teleportation corrections.

The [matching upper bound](../../QICLean/Circuit/Model/NetworkCut.lean)
`QuantumCircuit.PairNetwork.eventually_maximal_power` gives
$Q_1(j)=R_1(j)=M^j$, where $R_1$ is the independent-tensor rank.
For any network each product branch factors through the open
contraction of the nonterminal vertices. Its rank is at most the
cut product. This also bounds the output Schmidt number on the
closure of local protocols. The same cut minimizes all positive
powers.

More generally one threshold works for **every** finite input
and output dimension. For all $j$ beyond it, the
[states](../../QICLean/Circuit/Model/NetworkOutputs.lean) obtainable
at the two terminals and the [channels](../../QICLean/Circuit/Model/NetworkChannels.lean)
realizable from sender to receiver obey the exact tests

$$
\rho\ \text{obtainable}\iff\operatorname{SN}(\rho)\le M^j,\qquad
\Phi\ \text{realizable}\iff\operatorname{SN}(J(\Phi))\le M^j.
$$

Here $\rho$ is a density matrix and $J(\Phi)$ is the normalized
Choi matrix of a channel. The quantum network is supplied in
product bases with a single $d_e^j$-level pair at each edge. Grouping
$j$ equal pairs this way is a local change of basis. See the
[common-multiplier construction](deterministic-network-multipliers.md)
for the proofs of the two tests from exact transmission.

## Why the construction works

**A single message.** For an isometry
$U:X\otimes Y\to L\otimes R$ with a product expansion of length $r$,
orthonormalise the right factors in the Hilbert–Schmidt inner product.
Write $U=\sum_i C_i\otimes D_i$ in the resulting basis, of size at most
$r$. With $n=\dim Y$, tracing $U^*U=I$ over $Y$ gives
$\sum_i C_i^* C_i=nI_X$. Apply

$$
x\longmapsto n^{-1/2}\sum_i C_i x\otimes|i\rangle
$$

and send the index register. The other party applies the isometry
$|i\rangle\mapsto\mathrm{vec}(D_i)$ into $R\otimes Y$, and Bell-measures
the last factor against its input $Y$. For outcome $o$ the joint matrix is
$n^{-1}U(I\otimes W_o)$ with $W_o$ a Weyl unitary. The
[local completeness and branch identities](../../QICLean/Channel/Entanglement/Repeater/OneWay.lean)
hold on the full spaces. A joint correction is generally required.

**A change of local dimensions.** A permutation from $m\times n$ letters to
$n\times m$ letters can be chosen with product length at most

$$
\lfloor m/n\rfloor+20(1+\lfloor\log_2 n\rfloor)^2
\quad(m\ge n>0).
$$

A [dissection into squares](../../QICLean/Algebra/OperatorSchmidt/Exchange.lean)
provides a sum of local product matrices. The
[bound](../../QICLean/Algebra/OperatorSchmidt/ExchangeBound.lean) uses two
Euclidean dissections chosen to avoid large partial quotients. Kenyon's
[rectangle tiling theorem](https://arxiv.org/abs/math/9411215) gives
stronger logarithmic overhead. Only subexponential overhead on powers is
needed here. If $1/d<m/n<d$, the exchange of $m^k,n^k$ fits dimension
$d^k$ for every large $k$.

**General profiles.** Let $a_v,b_v$ be positive integral input and output
dimensions, $a(S)=\prod_{v\in S}a_v$, and similarly for $b$. Let $D(S)$
be the product on the edges crossing $S$. The
[routing criterion](../../QICLean/Algebra/DimensionFlow/Saturation.lean)
is exactly

$$
a(V)=b(V)=P,\qquad a(S)\le b(S)D(S)\quad(S\subseteq V).
$$

It implies a [circuit](../../QICLean/Circuit/Model/MessagePassing.lean)
changing $a^j$ to $b^j$ with every branch proportional to a joint unitary
for all large $j$. Only the local dimensions of the final registers are
specified. Independent delivery to multiple receivers would require additional
constraints. If only
$t$ has a nontrivial output then every correction is local to $t$.

**Induction.** A [tight cut](../../QICLean/Algebra/DimensionFlow/Cuts.lean)
separates two smaller feasible instances. Run one, send every crossing
register at full dimension, then run the other. Induct on the number of
nontrivial edges, breaking ties by the total dimension $P$. In the
remaining nontrivial case, all relevant registers lie in one component
and every cut with $D(S)>1$ has strict slack.

For large $\ell$, round $d_e^\ell$ down to the nearest power $w_e$ of $P$.
The loss is bounded per edge. Strict slack makes the profiles
$a^{\ell+2},b^{\ell+2}$ feasible at these rounded capacities. Delete one
nontrivial edge $xy$. Let $D'$ be the reduced cut product and choose
$p/q$ as the greatest of $1/w_{xy}$ and

$$
\frac{a(S)^{\ell+2}}{b(S)^{\ell+2}D'(S)}
\quad (x\in S,\ y\notin S).
$$

The reverse inequalities follow by multiplying two oppositely oriented
cut bounds and using submodularity of $\log D'$. Consequently adjoining
$q,p$ at $x,y$ to the input and $p,q$ to the output leaves a feasible
instance on the remaining edges. The displayed numerators and denominators
ensure $pq$ divides a power of $P$.

Apply induction to a sufficiently large power $k$ of the reduced problem.
The deleted edge can exchange the two additional factors back, since
$\max(p/q,q/p)\le w_{xy}<d_{xy}^{\ell+1}$. This handles a period of
$(\ell+2)k$ fresh copies using at most $(\ell+1)k$ copies of the resources.

**No external temporary registers.** The
[period argument](../../QICLean/Algebra/DimensionFlow/Powers.lean)
obtains the temporary dimensions from a fixed number of actual inputs
by gathering and redistributing. Run as many periods as possible,
redistribute the remaining factors to the required outputs, and route the
bounded remainder. The saving per period covers the finite extra cost.
The contents of temporary registers can change. Every branch acts
reversibly on the full input, so the receiver can undo all such changes.

## Relation to the literature

* [Cui, Ji, Yu and Zeng, arXiv:1602.00401v1](https://arxiv.org/pdf/1602.00401)
  define $Q_1$ and the root-regularised $Q$ in Definition 1. Theorem 5
  establishes the regularised cut formula for the tensor rank quantity
  $R$. Theorem 7 gives $Q_1\le R_1$. Together with the tensor cut bound,
  the exact transmission result therefore also implies $R_1(j)=M^j$
  for every sufficiently large $j$.
* [Cui et al., arXiv:1508.04644](https://arxiv.org/pdf/1508.04644)
  give equality for dimensions that are powers of a common base
  and counterexamples to unrestricted one-shot equality. The version
  relevant here allows independent local tensors.
* [Yu, arXiv:2110.00905v1](https://arxiv.org/pdf/2110.00905)
  proves equality for infinitely many common multipliers $k$ in the
  scaling $d_e\mapsto k d_e$. Raising each dimension to a power is a
  different operation. The [multiplier result](uniform-network-multipliers.md)
  uses separate arguments.

These comparisons isolate the quantifiers proved here. They do not
establish priority over all work on network capacities.
