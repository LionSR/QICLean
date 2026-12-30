# Exact quantum max-flow at every sufficiently large common multiplier

Let $G$ be a finite undirected network with two distinct terminals $s,t$
and one positive integer dimension $d_e$ on each edge. Replace every
dimension by $kd_e$, leave all legs at $s,t$ open, and contract a separate
tensor at each interior vertex. Write $R_1(k)$ for the largest possible
complex matrix rank. Write $M(k)$ for the minimum product of crossing
dimensions over cuts separating $s$ and $t$.

**From a subsequence to all large integers.** Yu's
[Theorem 5 and Corollary 1](https://arxiv.org/pdf/2110.00905v1)
give equality on an infinite subsequence and convergence of the ratio
to one. The result here gives

$$
\exists k_0\quad\forall k\ge k_0,\qquad R_1(k)=M(k).
$$

The local tensors can have entries in $\{0,1\}$. The same argument works
over every field of characteristic zero. The threshold depends on the
network. No assumption on the prime factors of $k$ is needed.

[The formal statement](../../QICLean/Algebra/DimensionFlow/OpenRank.lean)
is `DimensionFlow.eventually_maxFlow_minCut`. The stronger construction
is `DimensionFlow.eventually_openRank`. They refer to the matrix of the
original open legs. No encoder or decoder is counted in its rank.

## Models and prior work

- Cui, Freedman, Sattath, Stong and Minton
  [ask about the large common multiplier in §6, (6.2)](https://arxiv.org/pdf/1508.04644).
  We use their independent-tensor model, version I. The result does
  not impose equality between tensors at vertices of the same type.
- Cui, Ji, Yu and Zeng
  [give an explicit eventual-equality formulation in Conjecture 11, (14)](https://arxiv.org/pdf/1602.00401).
  Their §IV treats the two-relay example. The statement above answers
  that formulation for arbitrary finite networks, with the terminal
  groups represented by one vertex each. This is a statement about
  the maximal rank of Definition 3.
- In the terminal-set convention, identify all input endpoints with $s$
  and all output endpoints with $t$. Distinct incident edges remain
  distinct, even when parallel. Every admissible cut and its product
  correspond under this identification. The boundary tensor products
  are only reordered. A direct $s$–$t$ edge is an identity wire.
  In [the Lean definitions](../../QICLean/Algebra/DimensionFlow/OpenRank.lean)
  a loop uses one shared index. At a terminal it gives an extra
  unconstrained boundary label. At an interior vertex only diagonal
  entries on the loop can contribute. Either kind of loop leaves the
  maximum rank unchanged.
- [Hastings](https://arxiv.org/abs/1603.03717) studies a model with
  identical tensors. A requirement of shared tensors changes the
  problem. Our proof chooses separate local matchings and separate
  basis orderings.
- The [large-powers result](exact-network-powers.md) concerns edge
  dimensions $d_e^j$ and gives a deterministic circuit. The rank
  proof below concerns $kd_e$. Matrix rank alone does not imply that
  a particular branch can be implemented deterministically by LOCC.
  A [separate deterministic construction](deterministic-network-multipliers.md)
  uses coherently controlled registers and unbiased Bell measurements
  to create a pair of the full cut dimension by finite-round LOCC.

These comparisons identify which statements are strengthened. They
are not a claim of priority over work outside the sources checked.

## A more general cut theorem

Allow one input and one output leg at every vertex, with dimensions
$I_v=A_vk^{a_v}$ and $O_v=B_vk^{b_v}$. The constants $A_v,B_v$ are
positive integers and $a_v,b_v$ are nonnegative integers. For a vertex
set $S$, write $I(S)$ and $O(S)$ for products on $S$ and $D_k(S)$ for
the product of the crossing $kd_e$.

[The exact criterion](../../QICLean/Algebra/DimensionFlow/TensorCut.lean)
is `DimensionFlow.eventually_fullRank_iff`. A square nonsingular
contraction exists for every sufficiently large $k$ if and only if the
following conditions hold for every sufficiently large $k$,

$$
I(V)=O(V),\qquad I(S)\le O(S)D_k(S)\quad(S\subseteq V).
$$

In fact [the support theorem](../../QICLean/Algebra/DimensionFlow/Support.lean)
gives a permutation of the full external basis. Its nonzero matrix
entries count satisfying assignments to the edge indices. The
multiplicities need not be one. The converse follows by factoring any
contraction through a matrix index consisting of the crossing labels,
the output labels in $S$ and the input labels outside $S$. Its rank
is at most $O(S)D_k(S)I(V\setminus S)$.

## Construction

**1. Separate the exponents and the constants.** Comparing exponents
gives the inequalities for an integral unit flow. Orient the edges and
take a [minimum-support flow](../../QICLean/Algebra/DimensionFlow/UnitFlow.lean)
with active set $T$. At every vertex,

$$
a_v+\deg^-_T(v)=b_v+\deg^+_T(v).
$$

Thus external input slots and incoming active edges can be paired with
external output slots and outgoing active edges. No nonempty balanced
subset of $T$ remains.

Fix one feasible multiplier. By deleting edges successively and using
cut submodularity, find positive rational edge flows conserving the
dimensions at this multiplier. Divide the ratios on $T$ by that
multiplier. The degree identity cancels its powers. The resulting
[constant factors](../../QICLean/Algebra/DimensionFlow/Scaling.lean)
$p_e,q_e$ are positive integers and satisfy

$$
A_v\prod_{e\to v}p_e\prod_{v\to e}q_e
 = B_v\prod_{v\to e}p_e\prod_{e\to v}q_e.
$$

On each active edge either $p_e<d_eq_e$ or $(p_e,q_e)=(d_e,1)$.

**2. Split the common letter.** Let $P=\prod_e q_e$. For $k>P$ write
$k=K+R$ with $K$ divisible by $P$ and $1\le R\le P$. Treat the alphabet
as a disjoint sum of these two sizes. The internal variables of an
active edge before imposing the bond constraint are a forward $p_e$,
a backward $q_e$ and a forward $k$-letter.

In the $K$ summand swap the backward register with the letter's
$q_e$ factor. This lets each endpoint supply its own value of that
factor, leaving just $p_e K/q_e$ shared labels. In the $R$ summand
use $p_e R q_e$ shared labels. The total cost is

$$
p_e(K/q_e+R q_e)\le k d_e.
$$

For saturated edges this holds with equality. Otherwise multiply by
$q_e$ and use $p_e K+p_e Rq_e^2\le p_e k+k\le d_e q_e k$.
The [size lemma](../../QICLean/Algebra/DimensionFlow/Multipliers.lean)
only needs $k>P$ and $k\ge p_eP q_e^2$ for all $e$. These inequalities
also cover the inactive edges, which cost $p_eq_e$ each. Padding a
label space with disallowed values gives exactly the required bond
dimension.

**3. Close the internal wires.** Order a
[register of size $n$](../../QICLean/Algebra/DimensionFlow/OrderedRegisters.lean)
as a product of prime-sized chains with multiplicities. Equal products
of dimensions then give order isomorphisms by reindexing coordinates.
Order the two summands of a letter separately, with no comparisons
between them. The [vertex maps and edge exchanges](../../QICLean/Algebra/DimensionFlow/Ports.lean)
combine into an order isomorphism $F:X\times Z\to Y\times Z$ on the
external and internal variables. We need the relation

$$
x\sim y \quad\Longleftrightarrow\quad \exists z,\ F(x,z)=(y,z)
$$

to be a permutation. An arbitrary reversible map need not have this
property.

First solve for the [summand indices](../../QICLean/Algebra/DimensionFlow/Sectors.lean)
of the internal letters. Ordering the two labels as $0<1$ gives a
monotone iteration from the all-zero assignment. Disagreements between
two solutions would form a balanced subset of $T$ by counting the
disagreeing slots at each vertex. Thus the solution is unique.

With these indices fixed, the internal poset has a bottom. For a
fixed input $x$, iterate the internal update from that bottom to get
the least compatible assignment. Its external output is below every
other compatible output. At any fixed point, the order isomorphism
preserves the cardinality of the principal lower set. Cancelling the
positive contribution of $z$ gives
$|\mathord\downarrow x|=|\mathord\downarrow y|$. Comparable elements
of a finite poset with equal lower-set sizes coincide. The output is
therefore unique. Apply the [same argument](../../QICLean/Algebra/DimensionFlow/Feedback.lean)
to the inverse map.

**4. Realize the relation locally.** On each edge the two endpoint
tests sharing one label impose exactly the exchange from step 2.
Hide the incoming and outgoing port values locally at each vertex.
The resulting [vertex predicates](../../QICLean/Algebra/DimensionFlow/Support.lean)
ignore every nonincident edge. Their indicator tensors contract to
the [matrix of counts](../../QICLean/Algebra/DimensionFlow/Tensor.lean).
It becomes a nonsingular diagonal matrix after a row permutation.

**5. Return to the open terminal matrix.** Each cut is a monomial
$D_1(S)k^{|\partial S|}$. A cut minimizing at one
$k>\prod_e d_e$ [remains minimizing](../../QICLean/Algebra/DimensionFlow/Uniform.lean)
for every higher multiplier. Put its monomial on the input at $s$
and output at $t$. The resulting nonsingular contraction factors as
a decoder times the original open matrix times an encoder. The open
matrix has at least that rank. For the opposite inequality, group
the original terminal indices by identity matrices and use the cut
bound. Both steps are [formalized](../../QICLean/Algebra/DimensionFlow/OpenRank.lean).
