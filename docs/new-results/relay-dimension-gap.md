# A dimension and fidelity gap for two quantum relays

Take a source, two relays and one receiver. The source shares pairs of
dimensions $m,n$ with the two relays. The receiver shares pairs of
dimensions $\ell,h$ with them in the same order. The relays share one
more pair of dimension $r$. All five pairs are maximally entangled.
Assume $mn=\ell h=D>0$, $r>0$ and

$$
\alpha=m-(r-1)\ell>0,\qquad \beta=rn-h>0.
$$

The terminal cuts allow dimension $D$. For $r\ge2$ the other two cuts
have dimensions $r\ell n$ and $rmh$, both at least $D$ in this range.
Let $\Omega_d$ be the normalised maximally entangled projector and
$F_d=\mathrm{Tr}(\Omega_d\rho)$, the **squared** fidelity of the output
with the target pair. For every $1\le d\le D$,

$$
\left(\frac{d F_d}{D}\right)^3
\le 1-\frac{\alpha\beta}{24r^2D}.
$$

This holds throughout the closure of the set of outputs of adaptive
finite-round four-party LOCC. In particular, the largest exact dimension
in that closure satisfies

$$
d\le D-\frac{\alpha\beta}{72r^2}.
$$

The [Lean statements](../../QICLean/Circuit/Model/Bridge.lean) are
`QuantumCircuit.TwoRelay.dimension_overlap` and `dimension_loss`.
All the controls, discarded local systems and feedback are covered by
the product Kraus decomposition of a protocol. Closure is taken at fixed
input and output dimensions.

## A gap that grows with the arms

For a qubit bridge and crossed arms $m=h=3k$, $n=\ell=2k$ the cut gives
$288d\le1728k^2$. The result gives

$$
288d\le1727k^2,\qquad F_{6k^2}^3\le\frac{575}{576}
\qquad(k\ge1).
$$

The first inequality is `TwoRelay.qubit_scaled`, the second is direct
substitution. For $k=1$ the integer bound gives $d\le5$. For all $k$
the relative loss stays positive. The bridge is held **fixed**.
Scaling all five dimensions and taking independent copies of the whole
network are different operations, treated in the notes on
[common multipliers](uniform-network-multipliers.md) and
[network powers](exact-network-powers.md).

In this example stochastic full rank is possible even with the qubit
bridge. Here is a direct check. For $k=1$ take the product sum

$$
T=[I_2\ 0]\otimes[I_2\ 0]^{\mathsf T}
 +[0\ I_2]\otimes[0\ I_2]^{\mathsf T}.
$$

On a $3\times2$ array with rows $(a,b),(c,d),(e,f)$ the output rows are
$(a,b+c,d),(c,d+e,f)$. All entries of the input are recovered. Tensor
with the two local identities on $k$ levels. This yields $R_1=6k^2$ for
every $k$. On the deterministic side $5k^2$ levels can be sent by
combining the five-letter protocol with the two independent extra links
of dimension $k$ along each arm. Both comparisons here are mathematical
arguments. The Lean result above is the converse. The optimal constant
for large $k$ remains open in this argument.

## Mechanism

**1. Interior structure survives terminal operations.** In the
[product Kraus expansion](../../QICLean/Channel/Entanglement/Repeater/Bridge.lean),
absorb the shared relay pair. Each interior matrix $B$ is a sum of at
most $r$ terms $A_i\otimes B_i$ with sizes $\ell\times m$ and $h\times n$.
Each terminal branch has effective matrix $ABC$ where $A,C$ are the
terminal operators, with the input transpose absorbed into $C$.
There is no restriction of these terminal operators to unitaries.

Write $w(X)=\|X\|_2^2$ for squared Hilbert–Schmidt norm and
$s(X)=\|X\|_1$ for trace norm. A
[trace inequality](../../QICLean/Analysis/Majorization/RelayOverlap.lean)
gives

$$
|\mathrm{Tr}(ABC)|^6
\le w(A)\,s(B)^2\,w(C)\,w(ABC)^2.
$$

To see it, split $B=ST$ with $w(S)=w(T)=s(B)$.
Choose bases making $AS$ diagonal by singular value decomposition, and
let $z_i$ be the diagonal of $ABC$ in the corresponding conjugated basis.
Hölder interpolation bounds $|\sum_i z_i|^3$ by
$w(ABC)(\sum_i\sqrt{|z_i|})^2$.
Cauchy–Schwarz on the two diagonal factors, then on the matrix entries
in each one, gives the displayed bound. Trace preservation gives
$\sum w(A)w(B)w(C)=D^4$ and $\sum w(ABC)=D^2$.
[Summing over the instrument](../../QICLean/Channel/Entanglement/Repeater/Fidelity.lean)
shows that a single bound $s(B)^2\le bD w(B)$ on interior matrices implies
$F_D^3\le b$. Embedding the two $d$-level systems by the same local
inclusion multiplies their overlap by $d/D$.

**2. A local obstruction.** An
[isometry with a product expansion of length $r$](../../QICLean/Algebra/OperatorSchmidt/Isometry.lean)
and $m>(r-1)\ell$ requires $h\ge rn$. Indeed, forcing the left factors
to occur in any specified nonzero ratios costs at most $(r-1)\ell$
linear constraints. Restriction then forces every linear combination
of right factors to have scalar Gram matrix. Polarisation and removal
of dependent terms give $r$ mutually orthogonal isometries on the right.
If fewer than $r$ terms suffice the left input has a common kernel.
This is an exact obstruction. The argument below measures the loss.

**3. Quantitative restriction.** For any product sum $T$ of length at
most $r$ and any isometry $U$, put $E=w(T-U)$. Orthonormalise the
right factors in Hilbert–Schmidt norm. If fewer than $r$ remain, a left
common kernel gives $E\ge\alpha n$. Otherwise the same ratio constraints
give a subspace of dimension at least $\alpha$ on which $T$ is a single
product. [Completing the square](../../QICLean/Analysis/TraceInequality/ProductApproximation.lean)
shows that **every** linear combination $B$ of right factors satisfies

$$
n w(B)-s(B)^2\le e\, w(B),\qquad e=E/\alpha.
$$

**4. Packing the right factors.** Write $S=[B_1\ \cdots\ B_r]$ and
project onto its kernel by $P$. Then $p=\mathrm{rank}(P)\ge\beta$.
For $G=n S^*S-I$, $\mathrm{Tr}(GP)=-p$.
For every contraction $V$, the
[polarised estimate](../../QICLean/Analysis/TraceInequality/GramPacking.lean)
bounds the $(i,j)$ block by

$$
|\mathrm{Tr}(G_{ij}V)|\le12 e+\tfrac12 w(V).
$$

The estimate first centres $|B|$ around its scalar mean. The quadratic
term is controlled by the trace-norm deficit and the mixed term by
Cauchy–Schwarz with a quadratic penalty on $V$. Test with $V=P_{ji}$.
Because $\sum_{ij}w(P_{ji})=p$, one obtains
$p\le12r^2e+p/2$. This is what keeps the estimate independent of the
absolute size of the arms. Thus $E\ge\alpha\beta/(24r^2)$.
Optimise over scalar multiples of $T$ and take a polar unitary to get
$s(T)^2\le(D-\alpha\beta/(24r^2))w(T)$. Steps 1 and 4 now give the
overlap bound. Apply $3x-2\le x^3$ at $x=d/D$ for an exact target.

## Uniform over borrowed maximally entangled pairs

Take any finite product of extra maximally entangled pairs on the six
unordered pairs of parties. Group loans with the same endpoints into
one pair, using dimension one where necessary. Test the terminal pair
**and all the returns together**. Write $J_d$ for the resulting
probability, allowing the protocol to leave errors and correlations in
any of the registers. The [four-party theorem](../../QICLean/Circuit/Model/CatalyticBridge.lean)
gives exactly the same bound as in the unassisted case,

$$
d J_d\le D,\qquad
\left(\frac{d J_d}{D}\right)^3
\le 1-\frac{\alpha\beta}{24r^2D}\quad (1\le d\le D).
$$

The first inequality holds for any positive $d$. Both apply to limits
of finite-round LOCC at fixed dimensions, and the right sides are
uniform over all six loan sizes. For crossed $3k,2k$ arms with a
qubit bridge this gives $J_{6k^2}^3\le575/576$ and the same exact
alphabet bound $288d\le1727k^2$. See `Experiment.dimension_overlap`,
`receiver_cut`, `qubit_scaled` and `qubit_loss`. If the borrowed
pairs are returned exactly, their joint marginal is pure and hence
factors from the output. The joint test then measures just terminal
fidelity. Keeping only the terminal test and consuming loans is a
different task.

**The bridge pair.** Let the relays borrow another maximally entangled pair of arbitrary
size $f$ and include its return in the fidelity test. At the matrix
level the incoming bridge now permits product length $rf$. Closing
the returned pair by a diagonal sum could appear to increase this
length again. The [returned-bond estimate](../../QICLean/Channel/Entanglement/Repeater/ReturnedBond.lean)
avoids that loss. If $W_{ij}$ keeps the two returned legs open and
the full tensor has rank at most $rf$ across the relays, then

$$
s\left(\frac1{\sqrt f}\sum_i W_{ii}\right)^2
\le \left(D-\frac{\alpha\beta}{24r^2}\right)\sum_{ij}w(W_{ij}).
$$

Realign each matrix, placing the complete input and output of one
relay on each side. Test the contracted matrix against a polar
unitary. In these coordinates the test is tensorized with $I_f$.
Every singular value is repeated $f$ times, exactly matching the
increase in the rank budget. The proof uses a partial trace of the
projection onto the column space. This argument bounds joint
overlap even when the borrowed pair is returned imperfectly.

**Arm and direct pairs.** Let $a,b$ be the two source loan sizes,
$c,e$ the two receiver loan sizes and $g$ the direct loan size.
[Move the returned labels](../../QICLean/Channel/Entanglement/Repeater/ReturnedArms.lean)
so the two source arms are on the row side of the interior matrix and
the receiver arms on the column side. The direct pair contributes an
identity, assigned to the first relay. With $u=acg$ and $v=be$, the
input dimensions become $(mu,nv)$, the output dimensions
$(\ell u,hv)$. Thus $(D,\alpha,\beta)$ becomes $(Duv,\alpha u,\beta v)$.
The ratio $\alpha\beta/D$ is unchanged.

To check the normalization, write $H=ab$, $K=ce$, $N=DHKg$, $I=D^2HKg$.
After inserting the central pair, a product record has terminal
operators $T,S$. In the regrouped basis the corresponding matrices
are $A=T\otimes I_H$, $C=S^{\mathsf T}\otimes I_K$ up to ordering.
Let $W_{ij}$ include the direct identity and $Z_{ij}=AW_{ij}C$. Outer
sums below range over complete records. Trace preservation gives

$$
\sum w(A)w(C)\sum_{ij}w(W_{ij})=HKg I^2,\qquad
\sum\sum_{ij}w(Z_{ij})=I .
$$

The unnormalized sum of squared diagonal traces is $IfNJ_D$.
Step 1 with the returned bridge estimate gives
$(IfNJ_D)^3\le f^3 bN (HKg I^2) I^2$, where
$b=1-\alpha\beta/(24r^2D)$. Since $HKg I=N^2$ this gives the claim.
The inclusion of a smaller output alphabet costs only $d/D$, because
all borrowed labels pass through unchanged.

## Exact postselection with nonuniform loans

Let $t$ be the probability of producing the entire pure target at
dimension $D$ on any selected collection of records. Impose no condition
on the rest of the protocol. With flat loans the previous joint
overlap bound gives $t^3\le b$ since every successful record passes
the test. The [determinant argument](../../QICLean/Channel/Entanglement/Repeater/WeightedReturn.lean)
gives the stronger bound

$$
t\le b=1-\frac{\alpha\beta}{24r^2D}
$$

for **any independent pure pairs on all six links**, returned exactly
on success. In particular $t\le575/576$ on the crossed $3k,2k$ arms.
A product Kraus family of total effect at most the identity suffices.
This includes limits of successful subnormalized outputs on fixed
spaces. The failed records need not even have a product decomposition.

The precise [Lean theorem](../../QICLean/Circuit/Model/CatalyticBridge.lean)
is `QuantumCircuit.TwoRelay.Experiment.Filtered.success_le`.
It bounds the scale $t$ in the equation $\Phi(\sigma)=t\tau$.
On the $rf$ central input let the state be any unit vector. On the
return use any full-rank coefficient matrix $L$ of size $f$ with
$\sum_{ij}|L_{ij}|^2=1$. At the receiver and source apply the same
invertible filters $P,Q$ to the initial and final pure states,
identifying the two terminal spaces by local basis permutations.
The theorem itself allows unnormalized $\sigma,\tau$. When they have
the same nonzero trace, $t$ is the success probability on the
normalized states.

For the physical circuit specialization see
`QuantumCircuit.TwoRelay.Experiment.PureLoans.states` and
`PureLoans.success_event` in the same module. The first verifies
unit trace and positivity on both sides, and the second works
directly on a subset of complete circuit records.
Use Schmidt bases and omit zero weights
by choosing the loan sizes to be the Schmidt ranks. Use
$\Omega_r$ in ket form tensored with the pair $L$ on the central
input. Separate each terminal's new alphabet of dimension $D$ from
the borrowed labels. Apply the filter $\sqrt{s}\,\mathrm{diag}(\lambda)$
on one terminal half of each flat loan of size $s$ with desired
Schmidt amplitudes $\lambda$. Do this on the direct loan at only
one of its endpoints. These filters produce the same normalized
loans on both sides of the transformation. Local choices of Schmidt
basis can be absorbed into the product operations.

**How the weights cancel.** In each accepted record $x$, incorporate
$P,Q$ at input and their inverses at output into the terminal matrices.
The modified matrices $A'_x,C'_x$ have exactly the determinants of
$A_x,C_x$. Rank one of the accepted state forces

$$
A'_x W_{xij} C'_x=z_x L_{ij} I_N,\qquad
\sum_x |z_x|^2=tI/N.
$$

Keep the budget on the original matrices
$\sum_{xij}w(A_x)w(C_x)w(W_{xij})\le N^2 I$.
If $t>0$, some nonzero $z_x L_{ij}$ satisfies
$t w(A_x) w(C_x) w(W_{xij})\le N^3 |z_x L_{ij}|^2$.
AM–GM at the two ends then gives
$t w(W_{xij})\le N|\det W_{xij}|^{2/N}$.
For this $x$ every other block is proportional to the selected
one, with coefficients $L_{uv}/L_{ij}$. The full rank of $L$ cancels
the factor $f$ in the realignment rank budget. Apply the distance
estimate to $W=W_{xij}$ and conclude from
$N^2|\det W|^{2/N}\le s(W)^2\le bN w(W)$.

[Compactness](../../QICLean/Circuit/Model/ProductEvent.lean) follows
by retaining each effect and its output together, normalizing the
local Kraus factors, and taking a scaled convex hull. The scale is
bounded by the input dimension plus one. Thus for any fixed choice
of spectra, exact return at $t=1$ is excluded even from the closure
when $\alpha\beta>0$. This gives no uniform lower bound on approximate
return error as the loan spectra and dimensions vary.

## What the comparison establishes

* [Cui, Ji, Yu and Zeng, Theorem 10, equation (13)](https://arxiv.org/pdf/1602.00401)
  assert $Q_1(N_2)=Q_1(N_3)=5$. Their construction gives the lower bound
  five for $N_2$. The upper bound is inferred from a reported search on
  $N_3$. The [existing six-letter $N_3$ protocol](../../QICLean/Channel/Entanglement/Repeater/Network.lean)
  invalidates that inference. The argument above proves the five-level
  upper bound for $N_2$ independently and supplies a uniform bound for
  growing arms. For $N_3$ the hypothesis $\alpha>0$ fails.
* [Gesmundo, Lysikov and Steffan](https://arxiv.org/abs/2212.09794)
  study the maximum rank of a contraction on the bridge graph. The
  full-rank map above illustrates why a maximum-rank upper bound by
  itself can leave a macroscopic gap for deterministic distribution.
* The overlap bound on the full target already holds for arbitrary
  trace-preserving product Kraus families across the four parties.
  The joint overlap estimate uses maximally entangled loans. Exact
  success allows arbitrary pure pair spectra. We have no matching
  construction for the constants in either upper bound.
* [Gour, Phys. Rev. A 71, 012318](https://journals.aps.org/pra/abstract/10.1103/PhysRevA.71.012318)
  bounds the G-concurrence obtainable by tripartite remote
  entanglement distribution. The determinant and AM–GM technique is
  related. Here the two internal sites are separate, and the
  realigned rank obstruction persists under exact loan return.
* [Neven et al.](https://arxiv.org/pdf/2007.06256) give catalytic
  transformations of multipartite states. Allowing arbitrary mixed or
  multipartite catalysts changes the resource model. Even one direct
  pair with an unrestricted Schmidt spectrum rules out a uniform
  approximate-return gap by the [embezzlement construction of van Dam
  and Hayden](https://arxiv.org/pdf/quant-ph/0201041). The parties can
  approximately extract the target from that resource alone. These
  comparisons make no claim of exhaustive priority.
