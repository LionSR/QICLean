# Five-party stabilizer multi-entropy fails to reduce at index four

Two pure twelve-qubit stabilizer states have the same five parties, the same
$S_4^{(5)}$ and the same $S_4^{(k)}$ for **every** grouping into $k\le 3$ parties.
For every real convention parameter $b$ they satisfy

$$
\mathrm{GM}_4^{(5)}(b;\psi)-\mathrm{GM}_4^{(5)}(b;\phi)=\frac{\log 2}{32}>0.
$$

Consequently no state-independent function of the lower-party data gives this
genuine multi-entropy, even if the function uses the fixed partition, local
dimensions and unmerged entropy. Only one pair merger distinguishes the states.

## Question and scope

Akella, Iizuka and Miyata [2607.06050v1](https://arxiv.org/abs/2607.06050v1),
§I, p. 2, **before (1)**, propose a linear reduction for stabilizer states on
$q\ge4$ parties at integer replica indices $2\le n<q$. The proposal is also in
[version 2](https://arxiv.org/abs/2607.06050v2). Their (3) concerns the special
case $(q,n)=(4,3)$, which survives this counterexample. We use the normalized
replica contraction of Appendix A, (A2)–(A6), and group entire parties.

For the genuine five-party quantity we use Camargo, Iizuka and Nishida
[2612.15680v1](https://arxiv.org/abs/2612.15680v1), §2 (8). Each $S_\lambda$
sums once over unordered set partitions of the five parties of shape $\lambda$,
at the same $n=4$. Thus $S_{2111}$ sums over all ten pair mergers. In natural
logarithms the [existing definition](../../QICLean/Entropy/MultiEntropy/GenuineMultiEntropyFive.lean) is

$$
\mathrm{GM}_4^{(5)}(b)=S_4^{(5)}-\tfrac14 S_{2111}
 +\tfrac{1+4b}{10}S_{221}+\tfrac{1-16b}{20}S_{311}
 -\tfrac{1+4b}{20}S_{32}+bS_{41}.
$$

The result concerns general qubit stabilizer states. It leaves intact the
toric-code examples in the first paper and the pure finite-mode bosonic
Gaussian identities in §6.4 (35)–(37) of the second. Its §9 explicitly leaves
the qubit case $(5,4)$ open and discusses a separate qutrit obstruction.
This example settles the universal conjecture without classifying larger $q,n$.

## States and rank calculation

Give six vertices $0,\ldots,5$ the party labels $p=(0,0,1,2,3,4)$. Consecutive
entries of a path specify its edges.

| Graph | Construction |
|---|---|
| $A$ | Path $(5,0,4,3,2,1)$ |
| $B$ | Disjoint paths $(1,4,3)$ and $(0,5,2)$ |
| $C$ | Path $(5,0,2,1,4,3)$ |
| $D$ | $B$ with edge $\{3,5\}$ added |

Take $\psi=|A\rangle\otimes|B\rangle$ and $\phi=|C\rangle\otimes|D\rangle$.
Use $p$ on both factors, so the five parties hold $(4,2,2,2,2)$ qubits.
For a graph $G$ on $N$ vertices the amplitude of $z$ is
$2^{-N/2}(-1)^{\sum_{\{u,v\}\in E(G)}z_u z_v}$. It has unit norm.
The Pauli labels $(a,\Gamma a)$ for adjacency matrix $\Gamma$ give $2^N$
distinct eigenoperators up to phase, proving the stabilizer property. Disjoint
union multiplies amplitudes and contractions, so entropies add for the positive
contractions below.

All four graphs are bipartite. Use variables $y$ on the left class and $x$ on
the right, independently of the party grouping. For a map to $k$ labels, take
copies $t\in(\mathbb Z/n)^{k-1}$. Let $s_u$ be the unit shift for the label of
$u$, or zero for the last label. The contraction is the uniform average of
the sign of the sum of the unshifted and shifted graph phases. Reindexing the
left variables gives the binary phase

$$
\sum_{u\in L,t} y_{u,t}\sum_{v\sim u}
\big(x_{v,t+s_u}+x_{v,t+s_v}\big).
$$

Averaging over each $y_{u,t}$ forces its coefficient to vanish. If these
equations in the right variables have binary rank $d$, their solution fraction
is $2^{-d}$. In particular the rectangular coefficient matrix suffices. For
$n\ge2$ and $k\ge2$ this gives

$$
Z_n^{(k)}=2^{-d},\qquad S_n^{(k)}=\frac{d\log 2}{(n-1)n^{k-2}}.
$$

A single label gives rank zero. The Lean proof counts solutions by exact XOR
elimination. After clearing a pivot column from the other rows, toggling its
bit pairs their solutions, with exactly one solution per pair satisfying the
pivot equation. Induction gives $2^d$ times the solution count equal to the
number of all assignments.

The graph-state Gauss-sum method has precedents in Akella and Gadde
[2610.27080v1](https://arxiv.org/abs/2610.27080v1), (5)–(9) and Appendix A,
and Czech et al. [2610.26814v1](https://arxiv.org/abs/2610.26814v1),
§§2.3 and 5.1. The bipartite calculation works directly at even $n$.
At $n=4$ the identity $X^4-1=(X-1)^4$ over $\mathbb F_2$ prevents the
odd-index Fourier decomposition. The following ranks establish the failure
of the proposed identity.

## What the fourth party detects

For each of the $1+2^5+3^5=276$ maps from the five parties to one, two or
three labels, including unused labels, $d_A+d_B=d_C+d_D$. The same equality
holds without merging. The ten four-party groupings behave differently.

| Binary ranks at $n=4$ | $A$ | $B$ | $C$ | $D$ | $\psi$ | $\phi$ |
|---|---:|---:|---:|---:|---:|---:|
| Unmerged |606|480|597|489|1086|1086|
| Sum over pair mergers |1380|1128|1356|1158|2508|2514|

In lexicographic order $01,02,03,04,12,13,14,23,24,34$ the ranks for $\psi$
are $(225,252,252,225,267,267,258,228,267,267)$. For $\phi$ only $14$
changes, from $258$ to $264$. Joining parties 1 and 4 therefore detects a
difference in the number of independent replica constraints that disappears
under every further merger. The five-party term cancels, as do all the terms
depending on $b$. With denominator $3\cdot4^2=48$ at four parties, the
surviving difference is $(-1/4)(-6/48)\log 2=(\log 2)/32$.

For a concrete convention take $b=-3/32$. The common rank sums for
$221,311,32,41$ are respectively $876,504,120,36$. Substitution gives
$\mathrm{GM}_4^{(5)}(\psi)=(\log 2)/32$ and
$\mathrm{GM}_4^{(5)}(\phi)=0$. The individual entries and this example are
arithmetic checks. Lean directly proves the lower equalities, unmerged
equality, merger difference and gap for all $b$.

## Other replica indices

The earlier [stabilizer results](../../QICLean/Representation/StabilizerGraph/MultiEntropyStabilizer.lean)
in [#1644](https://github.com/LionSR/QICLean/pull/1644) prove qubit identities at
$n=2,3$, including the bipartition formula of Akella, Gadde and Pandey
[2601.16258v1](https://arxiv.org/abs/2601.16258v1), (51) and the paragraph
following it. The counterexample uses the first remaining index and the
smallest eligible party count at that index.

### Why the parity matters for this pair

The following **supplementary calculation on paper** explains the small
integers above. The Lean counterexample at $n=4$ does not depend on it.
For this pair and every integer $n\ge2$ we obtain

$$
\mathrm{GM}_n^{(5)}(b;\psi)-\mathrm{GM}_n^{(5)}(b;\phi)
=\begin{cases}
 0 & n\ \text{odd},\\
 \dfrac{n-2}{4n^2}\log 2 & n\ \text{even}.
\end{cases}
$$

Here is a direct derivation. Use only occupied labels, as an unused copy
coordinate repeats every equation $n$ times on separate variables. Take
party 0 as reference by subtracting its shift from all shifts. The other
distinct shifts then form a basis, since changing reference is invertible
over $\mathbb Z/n$. Work in the binary group algebra $R$ of the replica
lattice. Let $x,y,z,w$ be the translations for parties $1,2,3,4$ minus the
identity, respectively. They are zero, equal, or independent coordinate
differences according to the grouping. Write $X=xR$, and similarly for the
other letters. Set $T=y+z$. The four replica maps, with columns ordered by
increasing right vertex, are

$$
\begin{aligned}
A&=\begin{pmatrix}0&z&w\\x&0&0\\x+y&T&0\end{pmatrix},
& C&=\begin{pmatrix}x&0&w\\x&z&0\\0&T&0\end{pmatrix},\\
B&=\begin{pmatrix}0&z&0&T\\w&0&w+x&0\end{pmatrix},
& D&=\begin{pmatrix}0&z&0&T\\w&0&w+x&w+y\end{pmatrix}.
\end{aligned}
$$

Write $[U]$ for binary dimension, $K=\{v:zv\in W\}$ and
$H=\{v:zv\in W\cap X\}$. Project onto output 2, then 1, then 3, restricting
to the kernel of preceding outputs at each step. This gives

$$
\begin{aligned}
d_A&=[X]+[Z+W]+[y\ker x+TK],\\
d_C&=[X+Z]+[W+(X\cap Z)]+[TH].
\end{aligned}
$$

The sums of the first two terms differ by $-[K/H]$ since multiplication
by $z$ identifies $K/H$ with $(Z\cap W)/(Z\cap W\cap X)$. Apply rank-nullity
to $T$ on $K$ and $H$ and project $B,D$ onto output 1 first. This gives

$$
\begin{aligned}
d_A-d_C&=[(y\ker x+TK)/TK]-[(\ker T\cap K)/(\ker T\cap H)],\\
d_D-d_B&=[(Y\cap Z)/(Y\cap Z\cap(X+W))].
\end{aligned}
$$

Indeed the final column of $D$ adds $yv$ modulo $X+W$ when $Tv\in Z$,
which is equivalent to $yv\in Z$.

**Cancellations.** If $x=y$ or $x=z$, both differences vanish directly.
If $x=0$ or $x$ is a separate coordinate, write $R=R_0\otimes S$, with
$S=\mathbb F_2$ in the first case and $S=\mathbb F_2[\mathbb Z/n]$
for the $x$ coordinate in the second. Both $\ker(x|_S)$ and $S/xS$ have
dimension one. Since $K$ and $TK$ use the whole factor $S$, the first
quotient reduces to $Y/(Y\cap TK)$ over $R_0$. The other two quotients
reduce modulo $X$, since the second quotient is the image of
$z(\ker T\cap K)$ modulo $X$. Thus in the remaining algebra

$$
d_A-d_C=[Y]-[Y\cap TK]-[z(\ker T\cap K)]
       =[Y\cap Z]-[Y\cap Z\cap W]=d_D-d_B.
$$

For the middle equality, $Y\cap TK=T\{v:zv\in Y\cap W\}$, with kernel
$\ker T\cap K$ on this domain. Apply rank-nullity and use
$\ker z=Z^\perp$, $\ker y=Y^\perp$ for the coefficient dot product,
since a translation and its inverse have the same fixed vectors.

**Exceptional merger.** It remains to take $x=w\ne0$ distinct from $y,z$.
Now $H=K$. If $y$ or $z$ is zero both differences vanish. If $y=z\ne0$
both equal $n-1$. Otherwise $x,y,z$ are three independent coordinates
and precisely parties 1 and 4 have merged. Then $d_D-d_B=(n-1)^2$.
Writing $u=\sum_{i=0}^{n-1}(1+x)^i$, we have $\ker x=uR$ and
$K=xR+\ker z$. Thus $d_A-d_C$ is the dimension generated by $yu$ modulo
$x(y+z)R+y\ker z$.

For odd $n$, setting $x=0$ sends $u$ to 1 and identifies the quotient
generated by $yu$ with $yR_0/y\ker z$ in the two remaining coordinates
$R_0$. Multiplication by $u$ supplies the inverse. Its dimension is
$(n-1)^2$. For even $n$, $u\in xR$, so $yu=zu$ in the quotient and $xu=0$.
This leaves at most $n-1$ dimensions. Setting $z=y$ kills the denominator
and realizes all $n-1$ dimensions of the ideal generated by $yu$ on the
two remaining coordinates. The signed difference is therefore
$(n-1)-(n-1)^2=-(n-1)(n-2)$. Only this merger survives, with coefficient
$-1/4$ and normalization $(n-1)n^2$, proving the displayed formula.

In particular, allowing the lower data at other integer indices still does
not distinguish the pair. One can also see this from the tripartite
stabilizer normal form of Bravyi, Fattal and Gottesman
[quant-ph/0504208v1](https://arxiv.org/abs/quant-ph/0504208v1), §VI,
Theorem 5 after removing local pure factors, or
[2601.16258v1](https://arxiv.org/abs/2601.16258v1), §V, Theorem 1 and (31).
For $e$ Bell pairs and $g$ GHZ triples the sum of the three cuts is $2e+3g$
in bits, and the tripartite entropy is $e+(1+1/n)g$. These expressions at
$n=4$ determine both counts.

## Lean verification

- [BinaryElimination](../../QICLean/Entropy/MultiEntropy/BinaryElimination.lean)
  proves `MultiEntropy.BinaryElimination.count_mul_pow_rank`.
- [BipartiteReplica](../../QICLean/Entropy/MultiEntropy/BipartiteReplica.lean)
  proves `MultiEntropy.Bipartite.replicaContraction_eq_pow` and
  `MultiEntropy.Bipartite.multiEntropy_eq_rank` using the existing graph-state contraction.
- [GraphStateProduct](../../QICLean/Entropy/MultiEntropy/GraphStateProduct.lean)
  proves `MultiEntropy.multiEntropy_joinGraphs` for positive real contractions.
- [RenyiFourWitness](../../QICLean/Representation/StabilizerGraph/RenyiFourWitness.lean)
  proves `StabilizerGraph.isStabilizerState_graphState` and the lower equalities
  for the signed sum of the four factors. Permuting the reference label reduces
  the three-label check to $3^4$ cases.
- [RenyiFourMergers](../../QICLean/Representation/StabilizerGraph/RenyiFourMergers.lean)
  proves `StabilizerGraph.RenyiFour.contrast_five` and `contrast_mergers`.
- [RenyiFourCounterexample](../../QICLean/Representation/StabilizerGraph/RenyiFourCounterexample.lean)
  combines `StabilizerGraph.RenyiFour.lower_eq`, `five_eq`, `mergers_sub` and
  `genuine_sub` in the two final theorems below.

The changed-module build passed. The finite computations use kernel reduction.
Both final declarations and the listed proof dependencies checked with only
`propext`, `Classical.choice` and `Quot.sound`. From the repository root run

```sh
lake exe cache get
lake build QICLean.Representation.StabilizerGraph.RenyiFourCounterexample
lake env lean --stdin <<'LEAN'
import QICLean.Representation.StabilizerGraph.RenyiFourCounterexample
#print axioms MultiEntropy.BinaryElimination.count_mul_pow_rank
#print axioms MultiEntropy.Bipartite.replicaContraction_eq_pow
#print axioms MultiEntropy.Bipartite.multiEntropy_eq_rank
#print axioms MultiEntropy.multiEntropy_joinGraphs
#print axioms StabilizerGraph.isStabilizerState_graphState
#print axioms StabilizerGraph.RenyiFour.contrast_mergers
#print axioms StabilizerGraph.RenyiFour.genuine_sub
#print axioms StabilizerGraph.genuineMultiEntropyFive_four_counterexample
#print axioms StabilizerGraph.not_genuineMultiEntropyFive_four_of_lower
LEAN
```

## Independent exact check

The following Python 3 check uses integer bit masks and a separate pivot
dictionary. It tests all lower maps, the original grouping and all ten pair
mergers. The signed merger sums for $n=2,\ldots,7$ are $0,0,-6,0,-20,0$.
The runs with $n\ge5$ are controls outside the proposed range for five parties.

```python
from itertools import combinations, product

# Edge lists, from the left color class to the right.
graphs = (
    [(0,4),(0,5),(1,2),(3,2),(3,4)],
    [(4,1),(4,3),(5,0),(5,2)],
    [(0,2),(0,5),(1,2),(1,4),(3,4)],
    [(4,1),(4,3),(5,0),(5,2),(5,3)],
)
party = (0,0,1,2,3,4)

def ranks(n, k, f):
    R = list(product(range(n), repeat=k-1))
    loc = {x:i for i,x in enumerate(R)}
    def shift(v, x):
        a = f[party[v]]
        return loc[tuple((t + (a == j)) % n for j,t in enumerate(x))]
    def rank(edges):
        basis = {}
        for u in sorted({i for i,j in edges}):
            for x in R:
                row = 0
                for i,j in edges:
                    if i == u:
                        for v in (i,j):
                            row ^= 1 << (j*len(R) + shift(v,x))
                while row:
                    pivot = row & -row
                    if pivot not in basis:
                        basis[pivot] = row
                        break
                    row ^= basis[pivot]
        return len(basis)
    return tuple(map(rank, graphs))

def delta(r):
    a,b,c,d = r
    return a+b-c-d

for n in range(2, 8):
    expected = 0 if n % 2 else -(n-1)*(n-2)
    totals = {}
    for k in range(1, 6):
        for f in product(range(k), repeat=5):
            # For k >= 4 retain one labelling per unordered partition.
            if k >= 4 and list(dict.fromkeys(f)) != list(range(k)):
                continue
            r = ranks(n,k,f)
            pair = [i for i in range(5) if f.count(f[i]) == 2]
            assert delta(r) == (expected if k == 4 and pair == [1,4] else 0)
            if n == 4 and list(dict.fromkeys(f)) == list(range(k)):
                shape = tuple(sorted((f.count(j) for j in range(k)), reverse=True))
                old = totals.get(shape, (0,0,0,0))
                totals[shape] = tuple(x+y for x,y in zip(old,r))
                if k == 4:
                    print(pair, sum(r[:2]), sum(r[2:]))
    if n == 4:
        print(totals)
```
