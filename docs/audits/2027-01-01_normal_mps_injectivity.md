# How long a normal MPS can hide a boundary matrix

**The sharp length is $K=D(D-1)+1$.** Fix the bond dimension $D\ge2$ and
allow any finite physical alphabet. A translation-invariant matrix product
tensor $A=(A_1,\ldots,A_d)$ assigns a $D$-by-$D$ complex matrix to each
letter. A block of $n$ sites reads a virtual boundary matrix $H$ through

$$
\Gamma_n(H)_{i_1\cdots i_n}
   =\operatorname{tr}(H A_{i_1}\cdots A_{i_n}).
$$

Indeed, for the boundary matrix unit $H=E_{ba}$ this is precisely the
$(a,b)$ entry of the product. These entries are the open-chain amplitudes
with the two virtual ends fixed. In the one-dimensional version of the
[source definition](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/Papers/1903.09439/FinalversionOP.tex#L885-L890),
normality means that some $\Gamma_n$ with $n>0$ is injective. Its index
$i(A)$ is the least such $n$. Then every $\Gamma_k$ with $k\ge K$ is injective, and
even a trace-preserving pair can have $i(A)=K$. For $D=1$, a normal
family has a nonzero scalar letter and the positive index is one, also $K$.
The sharp bound answers
[Cirac, Garre-Rubio and Pérez-García, Question 3, p. 12](https://arxiv.org/pdf/1903.09439#page=12).

To see which physical test matters, write $S$ for the letter span,
$W_j=S^j$ for the span of words of **exactly** $j$ letters and
$E=M_D(\mathbb C)$. The nondegenerate bilinear trace pairing identifies
$\ker\Gamma_j$ with $W_j^\perp$. Thus $\Gamma_j$ is injective exactly
when $W_j=E$. The empty word by itself would make the index zero at
$D=1$ if we allowed length zero. Testing one input vector at a time only rules out
rank-one matrices in $W_j^\perp$. For example the traceless space takes
each nonzero vector onto the entire bond space when $D\ge2$, yet it misses
the scalar direction. This distinction is the reason the
[strict positivity proof](../new-results/exact-word-length.md#the-sharp-bound-for-one-input-at-a-time)
alone cannot settle injectivity.

## Where the proof lives

[TNLean PR 11712](https://github.com/LionSR/TNLean/pull/11712) proves the
upper bound over every algebraically closed field of characteristic zero.
[QICLean PR 1745](https://github.com/LionSR/QICLean/pull/1745) independently
closed dimension three in QICLean. These PRs merged 19 seconds apart.
The range $D^2-D+1\le\max i\le D^2-1$ for $D\ge4$ recorded the
general bounds within QICLean. TNLean's upper bound closes the gap of
$D-2$ over $\mathbb C$. QICLean supplies the shared word definitions and
its own sharp lower example. There is no reverse library dependency.

| Step | Formal statement |
|---|---|
| Exact words, blocking and trace pairing | [`Kraus.wordSpan`](../../QICLean/Kraus/WordSpan.lean), [`Kraus.block`](../../QICLean/Kraus/Blocking.lean), [`Kraus.isInjective_iff_injective_traceMap` and `Kraus.IsNormal`](../../QICLean/Kraus/Injectivity.lean) |
| Positive-length convention | [`MPSTensor.iIndex`](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Transfer/Primitivity/Definitions.lean#L143) |
| All exact powers at or above the threshold | [`MPSTensor.WordGrowth.full_companion` and `matrix_full_companion`](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Transfer/Primitivity/Growth/Companion.lean#L39) |
| Conversion to the blocked tensor | [`Kraus.IsNormal.isNBlkInjective_of_wordSpanBound_le`](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Transfer/Primitivity/Growth/Blocking.lean#L67) |
| Maximum over all normal complex MPS tensors | [`MPSTensor.isGreatest_iIndex`](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Examples/Wielandt/CompanionChannel.lean#L59) |

Below is a self-contained account over $\mathbb C$. It follows
[TNLean's growth proof](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/blueprint/src/chapter/ch08_wielandt_product.tex),
using a rank descent in place of the regular-operator argument at short
lengths. The [Lean check](#checking-the-statement) below separately compares
the literal boundary amplitudes to the formal maximum. The proof of the
maximum in TNLean uses its own companion pair. We give the alternative
QICLean witness first.

## A binary witness

Put $d=D-1$ for this example. On $e_0,\ldots,e_d$ let $L$ lower the level
by one and kill $e_0$, and put $R=(I-L)e_d e_0^*$. The pair
$(L,R/\sqrt2)$ preserves trace since the two input supports are
complementary. Scaling a letter by a nonzero scalar preserves every word span.

Between two resets, $RL^sR$ vanishes except for $s=d,d-1$, when it equals
$R,-R$ respectively. Every nonzero reset word therefore gives, up to scale,

$$
 L^a R L^b=(I-L)E_{d-a,b},\qquad
 0\le a,b\le d,\qquad n=a+1+b+t,\quad t\in d\mathbb N+(d+1)\mathbb N.
$$

All such paddings occur. Every $t\ge d(d-1)$ belongs to this semigroup,
since for $s=t\bmod d$ one has $t\ge d(d-1)+s\ge s(d+1)$.
At $K$ the smallest required padding is $d(d-1)$. Thus all displayed
basis elements occur. At $K-1$ the shift alone has vanished and
$a=b=d$ would require $d(d-1)-1$. This is negative for $d=1$.
Otherwise its residue requires at least $d-1$ copies of $d+1$, too many.
The missing basis element prevents full span. For $D=4$ this is the jump
from 15 independent matrices at length 12 to 16 at length 13.
See the [formal calculation](../../QICLean/Kraus/Wielandt/ExactLength/ShiftReset.lean).
For a small exact-arithmetic check in dimensions two through eight, run
`python3 docs/conjectures/wielandt_shift_reset.py` from the QICLean root.

## Suppose a direction is still missing at $K$

In the rest of the proof let $V=\mathbb C^D$, $E=\operatorname{End}(V)$,
$W_0=\mathbb C I$ and $W_N=E$ for some $N>0$. Suppose $W_K\ne E$.
There is no common nonzero proper invariant subspace, and
$\sum_{X\in S} XV=V$. Thus $SE=E$ and every full power stays full.
Likewise $ES=E$ by the common kernel test.

The proof has three stages. A missing direction at $K$ forces **precisely
the trace** to be missing. Then the short word spaces grow by only one
dimension per step, so two letters span $S$ and satisfy a strong identity
between their words. A second stretch of slow growth turns that identity
into scalar equations on overlapping intervals. Those equations contradict
nilpotence.

### Singular letters and ordered prefixes

We first show three consequences of failure.

* $S$ contains an invertible matrix.
* Every singular $J\in S$ is nilpotent.
* For any invertible $B\in S$ and $J\in S$, a nonzero $x\in\ker J$
  satisfies $Bx\notin\operatorname{im}J$.

Here is the counting argument, following
[TNLean's prefix estimates](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/blueprint/src/chapter/ch08_wielandt_singular.tex).
Order a finite spanning alphabet for $S$ as we wish. Order words at a
fixed length lexicographically. Write $A_w$ for a word product,
$C_w=\sum_{v<w}\operatorname{im} A_v$, $\pi_w$ for the quotient by $C_w$
and $P_w=\pi_w A_w$. Keep $w$ when $P_w\ne0$. At every level the ranks
of the kept words sum to $D$ by telescoping the successive column spans.

Every kept word has a kept child since $\sum_a A_a V=V$, and a discarded
word has none. Choose the first level $h$ where each kept word has only
one kept child. It exists since each split increases the count. There are
$m\ge h+1$ kept words there. Write the unique extension $wa=bv$. The
suffix $v$ is kept, since otherwise $A_{wa}V$ lies in earlier columns.
All earlier columns at length $h+1$ before $wa$ span just $C_w$.
Thus $\pi_w A_b$ kills $C_v$ and induces a map $T$ with
$P_w A_a=T P_v$. Its image on $\operatorname{im}P_v$ is all of
$\operatorname{im}P_w$ because the single child accounts for the whole
increase. Ranks cannot decrease along $w\mapsto v$.

After $t$ steps a head reaches a cycle of $r$ heads, all of rank $a$.
Around the cycle the maps $T$ compose to an isomorphism $U$ on the image
of a cycle head $P$. Then $P W_{j+r}\supset U P W_j$. Equality persists
by right multiplication, hence requires full dimension $Da$ since full
powers occur eventually. Starting at dimension one, $P W_j$ is full
by $r(Da-1)$ steps and stays full. The path into the cycle costs at most
$t$ more steps. If $r<m$, using $t+r\le m$ and $m+r(a-1)\le D$ gives

$$
 h+t+r(Da-1)\le D^2-1-(D-2)(m-r)\le K .
$$

When all cycles have $r<m$, lift through successive column quotients in
lexicographic order at length $K$. Earlier words already span all maps
into $C_w$ and the next head supplies all maps into its new quotient.
This gives $W_K=E$, impossible. Thus the entire level is a single cycle.

Put a nonzero singular $J$ first. Then $h>0$. If $J$ is not nilpotent,
the constant word makes a one-vertex cycle, impossible since $m\ge2$.
If $0\ne x\in\ker J$ and $Bx\in JV$ for an invertible letter $B$, put
$B$ second. Every kept head starts with $J$ or $B$. Hence
$\pi_w A_b x=0$ in every transition, since either $A_b=J$ or $JV\subseteq C_w$.
But for the first head $v$ whose cumulative columns contain $x$, the vector
$\pi_v x$ is nonzero in $\operatorname{im}P_v$. Its incoming map $T$
cannot kill it on a cycle. The same proof works if $Sx\subseteq JV$,
without a second invertible letter.

Finally, if all letters are singular, choose $J$ of maximum rank in $S$.
For $x\in\ker J$, $Y\in S$, one has $Yx\in JV$. Otherwise project onto
$JV$ killing $Yx$. After projection, $tJ-Y$ is onto $JV$ for generic $t$
by restriction to a complement of $\ker J$. Before projection it also
hits $-Yx$, contradicting maximal rank. This proves all three assertions.

### Forcing a conjugation symmetry

Fix an invertible $B\in S$ and write $d_j=\dim W_j$.
The inclusion $BW_j\subseteq W_{j+1}$ shows strict growth before fullness.
Indeed equality would persist under right multiplication and freeze
the dimension. In particular $S$ has dimension at least two.

Let $L_B=[B,E]$. Its dimension is at most $D^2-D$, since in Jordan form
the blockwise polynomials in each individual Jordan block already give
$D$ independent commuting matrices. Write $r_j=\dim(W_j\cap L_B)$.
Multiplication by $B$ on the left sends this intersection into the next
one. If $W_jB\ne BW_j$, some $[B,Y]$ with $Y\in W_j$ lies outside $BW_j$,
so $r_{j+1}>r_j$. Thus $BW_j=W_jB$ at some $1\le j\le K$.
One $j$ works for **every** invertible letter. Each equality is closed
in the invertible locus, since $B W_j B^{-1}\subseteq W_j$ gives polynomial
conditions after clearing the determinant. Finitely many proper polynomial
zero sets cannot cover a nonempty open subset of a complex vector space.

Write $T=B^{-1}S$. Each $R\in T$ is diagonalizable. Otherwise a Jordan
chain at $\lambda$ gives $0\ne x\in\ker(R-\lambda I)\cap\operatorname{im}(R-\lambda I)$,
excluded above with $J=B(R-\lambda I)$. Two distinct eigenvalues of a
nonscalar $R$ give two singular letters of the form $BR-\lambda B$.
Both are nilpotent, hence $\operatorname{tr}B=0$. In particular
$\operatorname{tr}S=0$.

In fact $T$ contains some $R$ with at least three eigenvalues. Otherwise
every $Y\in T$ satisfies a quadratic equation. A nonzero traceless $Y$
would have $\operatorname{tr}(Y^2)\ne0$, by its two eigenvalues and their
positive multiplicities. Two independent traceless elements $Y,Z$ are
then impossible, since $\operatorname{tr}((tY+Z)^2)$ has a root.
So $T$ is spanned by $I$ and one element satisfying a quadratic, and
is an algebra. At the common symmetry length $j$, we would have
$W_{j+1}=W_j BT=BW_jT=BW_j$ since $ST=S$. This contradicts strict growth.

### Why a symmetric power must contain every traceless matrix

Let $U=W_j$ be any positive power preserved by conjugation by all
invertible letters. We give the details of the
[three-projection argument](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/blueprint/src/chapter/ch08_wielandt_corners.tex).
The Lie normalizer

$$
\mathfrak l=\{Z\in E:[Z,U]\subseteq U\}
$$

contains $I$ and is closed under brackets and conjugation by $B$.
For $R\in T$, conjugation by $I-tR=B^{-1}(B-tBR)$ preserves $U$ for small $t$.
Differentiating the conjugation action at $t$ shows that
$R(I-tR)^{-1}\in\mathfrak l$ (the sign is immaterial). Expanding at zero gives all powers of $R$,
and interpolation gives all its spectral projections. The same holds for
each conjugate $T_i=B^{-i}TB^i$. Since
$T_{N-1}\cdots T_0=B^{-N}W_N=E$, the associative algebra generated by
$\mathfrak l$ is $E$.

**An auxiliary dichotomy.** Every unital subalgebra $A\subseteq E$ with
$[\mathfrak l,A]\subseteq A$ is either scalar or all of $E$.

First $A$ is simple. Its trace radical $J=\{X\in A:\operatorname{tr}(XA)=0\}$
is a two-sided ideal stable under brackets with $\mathfrak l$ by trace
cyclicity. All its members are nilpotent since all their positive powers
have zero trace (use the Vandermonde matrix on the distinct nonzero
eigenvalues). Choose $v\ne0$ minimizing $\dim Jv$. If $0\ne w\in Jv$,
then $Jw=Jv$ by minimality, so some member of $J$ fixes $w$. Thus $J$
has a nonzero common kernel. It is invariant under $\mathfrak l$ and
therefore $E$, so $J=0$.

For any two-sided ideal $H$ of $A$, the trace pairing remains nondegenerate
on $H$. Indeed $X\in H$ orthogonal to $H$ has $XH$ orthogonal to $A$,
hence $XH=0$. Thus $(Xa)^2=0$ for $a\in A$, so $X$ is orthogonal to
$A$ and vanishes. Represent the trace on $H$ by pairing with $P\in H$.
Then $PY=YP=Y$ on $H$ by nondegeneracy, so $P^2=P$ and $aP=PaP=Pa$
for $a\in A$. For $Z\in\mathfrak l$, $[Z,P]\in A$ commutes with $P$.
Differentiating $P^2=P$ by $[Z,\cdot]$ gives $[Z,P]=2P[Z,P]$, so
$[Z,P]=0$. Consequently $P$ is scalar and $H$ is zero or all of $A$.

Let $C$ be the commutant of $A$. A nonzero element of $C$ cannot annihilate
a nonzero member of $A$ since its annihilator in $A$ is a proper ideal.
Each idempotent $Q\in\mathfrak l$ belongs to $A$ or $C$. Indeed
$\{a\in A:aQ\in A\}$ is a two-sided ideal since $[Q,A]\subseteq A$,
and it contains $Z=[Q,a]$ because $2ZQ=Z-[Q,Z]$. If some $Z$ is
nonzero the ideal contains $I$, giving $Q\in A$.

Thus all the nonzero spectral projections of each relative letter lie
on the same side, by orthogonality. Hence every $T_i\subseteq A\cup C$
lies wholly in one side by linearity. If both sides are proper, both
kinds occur because the product is $E$. Each kind supplies three nonzero
orthogonal idempotents $P_1,P_2,P_3$ summing to $I$, by grouping the
spectral projections of a letter with three eigenvalues. A triple in $A$
gives an injection $C^3\to E$ by $(Y_i)\mapsto\sum_i P_iY_i$.
The reverse estimate also holds, so $\dim A+\dim C\le 2D^2/3$.
But in $B^{-j}W_j=T_{j-1}\cdots T_0$ we may group the $A$ and $C$
factors separately. Both partial products grow by inclusion since
$I\in T_i$. Their dimension sum starts at two and increases at each
step through $K$ by strict growth of $d_j$. This contradicts
$K+2>2D^2/3$, proving the dichotomy.

**From three projections to all matrices.** Choose such a triple in
$\mathfrak l$. For $Z\in\mathfrak l$ each off-diagonal block $P_i ZP_j$
is in $\mathfrak l$. Successive brackets with $P_i,P_j$ isolate the
sum of opposite blocks up to sign, and one more gives their difference.
Call these blocks edges. Two consecutive edges through three distinct
vertices multiply to their commutator.

Take $A$ spanned by $I$ and products along paths visiting all three
vertices. It is a unital algebra stable under brackets with edges by
concatenation, and with block-diagonal members of $\mathfrak l$ by the
product rule. It contains a nonzero off-diagonal block. Indeed some edge
$X=P_iXP_j$ is nonzero since $\mathfrak l$ generates $E$. For the third
vertex $k$ we have $X E P_k\ne0$. Expand a nonzero such product in
members of $\mathfrak l$ and commute diagonal parts out to the left.
Their commutators with edges remain edges with the same endpoints.
Some surviving path from $k$ through $j$ to $i$ is nonzero.
Thus $A=E$ by the dichotomy.

Every path visiting all three vertices and having distinct endpoints
reduces to an edge in $\mathfrak l$. Contract consecutive steps through
three distinct vertices, retaining all three vertices until just two
steps remain. To justify the choice of contraction, take a segment
$a,b,c$ of distinct vertices. If $b$ recurs, contract there. If it is
unique, any preceding vertex must be $c$ and any following vertex must
be $a$. With at least two extra steps, one can therefore contract at
a repeated $a$ or $c$ (on a single side the letters alternate). With
exactly one extra step the endpoints would coincide.
It follows that $\mathfrak l$ contains every off-diagonal block of $E$.
Their brackets give all traceless matrices by matrix units, so with
$I$ we get $\mathfrak l=E$.

Now $U$ is closed under brackets with every matrix and contains a
nonscalar matrix by strict growth. In a suitable basis that matrix has
a nonzero off-diagonal entry. The same brackets with coordinate
projections isolate a matrix unit, whose brackets with arbitrary
matrices generate the entire traceless space. Consequently the first
positive common symmetry can only occur at $K$, and

$$
 W_K=\ker\operatorname{tr}.
$$

### Short lengths grow one dimension at a time

Choose a single invertible $B\in S$ with $BW_j\ne W_jB$ for every
$0<j<K$, by the same polynomial avoidance. Then the $K-1$ strict
increases from $r_1$ to $r_K$ exhaust the commutator dimension $D^2-D$.
It follows that $r_1=0$ and $r_{t+1}=t$ for $0\le t<K$. Hence
$\dim[B,W_t]\le r_{t+1}=t$ for $t<K$.

We give a rank argument which covers $t=D-1$ as well. If a nonzero
$P\in W_\ell$ commutes with $B$ and has rank $r$, then

$$
 K+1<\ell+Dr.
$$

Indeed $B$ preserves $PV$ and is invertible there. The dimensions of
$W_s$ restricted to $PV$ increase strictly until they reach $Dr$.
Right multiplication by $B$ preserves the restricted dimension, and
equality between two steps would propagate by left multiplication.
Starting with the identity takes at most $Dr-1$ steps. If
$K-\ell\ge Dr-1$, we could therefore choose $Y\in W_{K-\ell}$ with
$\operatorname{tr}(YP)\ne0$, by matching on $PV$ any map pairing
nontrivially with $P$. This contradicts $W_K=\ker\operatorname{tr}$.

Now take $t<D$ and $Z\in W_t$ commuting with $B$. If $Z$ is independent
of $B^t$, every $Z-cB^t$ is nonzero and the last inequality gives it
nullity at most one. Starting at $P=I$, choose $c$ an eigenvalue of
$B^{-t}Z$ on $PV$ and replace $P$ by $(Z-cB^t)P$. The current $P$ is a
polynomial in $B,Z$, so $PV$ is invariant under both operators. The
chosen eigenvalue gives a nonzero kernel on $PV$ and nullity on $V$ is
at most one. Each step therefore drops the rank by exactly one.
After $D-1$ steps we have rank one at length $(D-1)t$, impossible
since $(D-1)t+D\le K$. Therefore the kernel of $[B,\cdot]$ on $W_t$
is the line through $B^t$. Together with strict growth this proves

$$
 d_t=t+1\qquad (0\le t<D).
$$

This [rank descent](https://github.com/LionSR/QICLean/blob/e236bf73595e2957fdb0f3b2ef852bdb32f3609f/QICLean/Kraus/Wielandt/ExactLength/Commuting.lean#L85)
was checked separately in Lean. TNLean's
[eigenvector argument](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Transfer/Primitivity/Growth/Long/Injection.lean)
uses only $t\le D-2$ and handles the next case by a separate chain argument.

### No letter of corank one

The case $D=2$ is already impossible since $d_3\ge4$ by strict growth.
Suppose $D\ge3$ and a singular letter $J$ has nullity one. It is a single
nilpotent Jordan block. Its kernel is spanned by $u$, and $Bu$ is outside
$JV$. Up to rescaling $B$, we have a basis $e_i=J^i Bu$ with $e_{D-1}=u$.
Write $p_i$ for the dual basis. The two letters $B,J$ span $S$.

For $1\le t<D$ a basis of $W_t$ is
$J^t$ together with $J^i B J^{t-1-i}$ for $0\le i<t$.
On $e_{D-t+i}$ the $i$th placement gives $e_i$, while earlier placements
and $J^t$ vanish. Take the largest index in a putative dependence.
The dimension formula now gives the basis. Hence

$$
 W_tu=\mathbb C e_{t-1},\qquad p_0 W_t=\mathbb C p_0 B J^{t-1}.
$$

Taking $BJ^i B$ on $u$ shows $Be_i\in\mathbb C e_{i+1}$ for $i\le D-3$.
The only unknown column is $w=Be_{D-2}$, with $w_{D-2}=0$ by the trace.
Put $\gamma=w_0$, so $p_0 B=p_{D-1}+\gamma p_{D-2}$.
The row identity for $BJ^iB$, $1\le i\le D-3$, applied to $e_{D-2}$
gives $w_j+\gamma w_{j-1}=0$ for $2\le j\le D-2$.

Put $P=BJ^{D-1}=e_0p_0$. If $\gamma\ne0$, the recurrence backwards gives
$w=\gamma e_0+w_{D-1}u$. Then $Y=BJ^{D-2}$ sends $e_0$ to $w$ and kills
$u$, so $\operatorname{tr}(Y^{D-1}P)=\gamma^{D-1}$ at length
$(D-1)^2+D=K$, impossible. Hence $w=w_1 e_1+w_{D-1}u$.
In odd dimension $D=2b+1>3$, $Z=BJ^{D-3}$ sends $e_1$ to $w$ and
kills $u$, so $\operatorname{tr}(BJ^{D-2}Z^bJP^b)=w_1^b$ at length
$D+b(D-2)+bD=K$. Thus $w_1=0$ in odd dimension, including $D=3$
by the trace of $B$. Grade $e_i$ by $i$ modulo $D$ in odd dimension and
modulo two in even dimension. Both letters increase the grade by one.
No fixed length can span $E$, a contradiction.

### Two letters and a first return

Take $R\in B^{-1}S$ with at least three eigenvalues and write $Y=BR$.
The three matrices $B^2,BY,YB$ are independent since $BS\ne SB$.
They span $W_2$, so expanding $Y^2$ gives
$(Y-aB)(Y-bB)=cB^2$ for scalars $a,b,c$.
If $c\ne0$, start with an eigenvector $v$ of $R$. Whenever
$Yv\in\mathbb C Bv$, the identity forces $(Y-bB)v$ to be a nonzero
multiple of $Bv$, and then $YBv\in\mathbb C B^2v$. Inductively every
$W_jv$ is a line. Thus $c=0$. If $a\ne b$, $\ker(Y-aB)$ is a nonzero
proper subspace preserved by both factors, impossible.
Replace $R$ by $R-aI$ and put $X=BR$. We have $X^2=0$.
Since all eigenspaces of $R$ have dimension at least two and at least
two eigenvalues are nonzero, $r=\operatorname{rank}R\ge4$.

Set $R_i=B^{-i}R B^i$. Let $m$ be the first positive distance with
$R_m R\ne0$. It exists and $2\le m\le D/r$.
Indeed $R_1 R=0$ and for any initial run of vanishing distances
$1,\ldots,s-1$, we have $R_jR_i=0$ whenever $0\le i<j<s$.
On its own image $R_j$ is invertible by diagonalizability, so the first
$s$ images are in direct sum. Indeed in a dependence, applying the
operator with largest index kills all earlier terms and detects its own.
In particular $4m\le D$.

For $t<D$, $B^{-t}W_t$ has basis $I,R_0,\ldots,R_{t-1}$.
These are the words with at most one insertion of $X$, after division.
Indeed at each step $t>0$, if $R_t$ were in the previous span,
conjugation by $B$ would preserve $B^{-t}W_t$, contrary to the choice
of $B$. The dimension formula proves the assertion by induction.
Since $m+1<D$, we have a relation

$$
 R_m R=cI+\sum_{i=0}^m b_i R_i .
$$

Here $c\ne0$. Suppose $c=0$. For any $Rv=\lambda v$ with
$v\ne0,\lambda\ne0$, the intermediate $R_i$ kill $v$, giving
$(\lambda-b_m)R_m v=b_0\lambda v$. If $b_0\ne0$, $B^m v$ is again
an eigenvector of $R$ at a nonzero eigenvalue. All intermediate iterates
lie in $\ker R$. Iterating forces $W_jv=\mathbb C B^jv$ for every $j$.
If $b_0=0$, $R_m(R-b_m I)$ has image in both the kernel and the image
of $R_m$, so $R_mR=b_mR_m$ with $b_m\ne0$. Choose $\lambda\ne0,b_m$.
Then $R_m v=0$ and $R_{i+m}R_i=b_mR_{i+m}$ gives $R_i v=0$ for
every $i>0$, again forcing the line. These contradictions prove the claim.

### Turning a matrix relation into scalar equations

This is the decisive step in
[TNLean's proof](https://github.com/LionSR/TNLean/blob/7ca94d587a7cdc49d73387649133ca175acdd921/TNLean/MPS/Transfer/Primitivity/Growth/Long/Obstruction.lean#L76).
Strict growth and $d_K\le D^2-1$ leave at most $D-3$ excess dimensions
above growth by one. Partition the first $(D-2)(D+1)=K-3$ steps into
$D-2$ intervals of length $D+1$. On some interval starting at $a$,
every increment is one. Thus

$$
 U_i=W_{a+i+1}/(W_{a+i}B)
$$

is one-dimensional for $0\le i\le D$ and $U_{D+1}$ is nonzero.
Left multiplication by $Y\in S$ maps $U_i$ into $U_{i+1}$, and these
images together span the target. Choose a nonzero linear functional
on $U_{D+1}$ and work backwards. In one dimension all functionals
are proportional, so we obtain nonzero functionals $f_i$ on $U_i$
and $g_i$ on $S$ with

$$
 f_{i+1}(YZ)=g_i(Y) f_i(Z) .
$$

Consequently every matrix relation on words of a fixed length holds
on **every subinterval** of sites $0,\ldots,D$ when each letter at
site $i$ is replaced by $g_i$ of that letter, numbering from the right.
Indeed apply the relation to a vector where the starting functional is
nonzero, evaluate at the end, and cancel the starting value.

Write $t_i=g_i(B)$, $x_i=g_i(X)$. No pair $(t_i,x_i)$ vanishes.
Call a site active when $x_i\ne0$. Consecutive active sites have distance
at least $m$, since otherwise $XB^{s-1}X=0$ for their distance $s<m$
would evaluate nontrivially. On the other hand every interval of $m+1$
sites contains an active site. Otherwise the first-return identity

$$
 XB^{m-1}X=c B^{m+1}+\sum_{j=0}^m b_j B^{m-j} X B^j
$$

would give $0=c\prod t_i\ne0$. Put an active site $i$ at an interior
offset $j$ of such an interval. No other site in the interval is active,
so cancellation gives $c t_i+b_j x_i=0$. There is an active site in
$[m,2m]$. Since $4m\le D$, it can occupy every interior offset.
Thus $b_1=\cdots=b_{m-1}$. Every interior site of $[0,D]$ lies at some
interior offset, giving

$$
 x_i=0\quad\text{or}\quad c t_i+b_1 x_i=0
 \qquad (1\le i\le D-1).
$$

Choose an eigenvalue $\lambda$ of $R$ avoiding $0$ and the possible root
of $c+b_1\lambda=0$. There are at least three choices before the exclusions.
Now $g_i(X-\lambda B)=x_i-\lambda t_i\ne0$ at every interior site, so
$(X-\lambda B)^{D-1}\ne0$. But $X-\lambda B=B(R-\lambda I)$ is singular,
hence nilpotent, and its nullity is at least two. A nilpotent of rank
at most $D-2$ vanishes to power $D-1$ by restricting it to its image.
This contradiction proves $W_K=E$.

## Checking the statement

The check below uses the matrix product itself to define the amplitude
map on words `Fin n → α`. It tests the following points.

1. The least positive injective length exists precisely under normality
   and equals `iIndex`. In particular a default value for the infimum of
   the empty set cannot supply a witness.
2. The maximum is taken over all finite alphabets. The main theorem
   covers $D\ge2$. We check $D=1$ separately using a scalar identity letter.
   For $D\ge2$ we also check each exact length $k\ge K$ without
   assuming normalization or finiteness of the alphabet.
3. For $D\ge2$ the same maximum holds with two trace-preserving letters. This check
   uses QICLean's shift and reset and the matrix-space theorem directly,
   independently of TNLean's example.

<details>
<summary>Lean derivation in the TNLean environment</summary>

```lean
import TNLean.MPS.Transfer.Primitivity.Growth.Companion
import TNLean.MPS.Examples.Wielandt.CompanionChannel
import QICLean.Kraus.Blocking
import QICLean.Kraus.Wielandt.ExactLength.ShiftReset
import QICLean.Kraus.Wielandt.Inequality.Shitov

open MPSTensor

namespace BoundaryAudit

variable {D : ℕ} {α : Type*}

abbrev Mat (D : ℕ) := Matrix (Fin D) (Fin D) ℂ

noncomputable def amplitudes (A : α → Mat D) (n : ℕ) (X : Mat D) (w : Fin n → α) : ℂ :=
  (X * ((List.ofFn w).map A).prod).trace

theorem span_iff (A : α → Mat D) (n : ℕ) :
    Function.Injective (amplitudes A n) ↔ Kraus.wordSpan A n = ⊤ := by
  have hp (w : List α) : (w.map A).prod = Kraus.evalWord A w := by
    induction w with
    | nil => rfl
    | cons i w ih => simp only [List.map_cons, List.prod_cons, ih, Kraus.evalWord]
  have he : amplitudes A n = fun X w => (Kraus.block A n w * X).trace := by
    funext X w
    rw [amplitudes, hp, Matrix.trace_mul_comm]
    rfl
  rw [he]
  exact (Kraus.isInjective_iff_injective_traceMap (Kraus.block A n)).symm

theorem matches_index (A : α → Mat D) (k : ℕ) :
    IsLeast {n : ℕ | 0 < n ∧ Function.Injective (amplitudes A n)} k ↔
      Kraus.IsNormal A ∧ iIndex A = k := by
  simp_rw [span_iff]
  let P := {n : ℕ | 0 < n ∧ Kraus.wordSpan A n = ⊤}
  change IsLeast P k ↔ P.Nonempty ∧ sInf P = k
  constructor
  · intro h
    have hp : P.Nonempty := ⟨k, h.1⟩
    exact ⟨hp, le_antisymm (Nat.sInf_le h.1) (h.2 (Nat.sInf_mem hp))⟩
  · rintro ⟨h, rfl⟩
    exact ⟨Nat.sInf_mem h, fun _ hn => Nat.sInf_le hn⟩

theorem source_maximum (hD : 0 < D) :
    IsGreatest {k : ℕ | ∃ d : ℕ, ∃ A : Fin d → Mat D,
      IsLeast {n : ℕ | 0 < n ∧ Function.Injective (amplitudes A n)} k} (D ^ 2 - D + 1) := by
  simp_rw [matches_index]
  rw [show D ^ 2 - D + 1 = D * (D - 1) + 1 by rw [Nat.mul_sub, mul_one, pow_two]]
  by_cases two : 2 ≤ D
  · exact MPSTensor.isGreatest_iIndex two
  have hd : D = 1 := by omega
  subst D
  constructor
  · let A : Fin 1 → Mat 1 := fun _ => 1
    have ht : Kraus.wordSpan A 1 = ⊤ := by
      rw [Kraus.wordSpan_one]
      apply top_unique
      intro X _
      have hx : X = X 0 0 • A 0 := by
        ext i j
        rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
        simp [A]
      rw [hx]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    exact ⟨1, A, (matches_index A 1).mp
      ⟨⟨by decide, (span_iff _ _).mpr ht⟩, fun _ hn => hn.1⟩⟩
  · rintro n ⟨_, A, hn, rfl⟩
    exact MPSTensor.iIndex_le_companion hn

theorem full_at_every_length (hD : 2 ≤ D) (A : α → Mat D)
    {N k : ℕ} (hn : 0 < N) (hf : Function.Injective (amplitudes A N))
    (hk : D ^ 2 - D + 1 ≤ k) : Function.Injective (amplitudes A k) := by
  rw [span_iff, Kraus.wordSpan_eq_span_range_pow] at hf ⊢
  apply WordGrowth.matrix_full_companion (by simpa) hn hf
  simpa only [Fintype.card_fin, Nat.mul_sub, mul_one, pow_two] using hk

/-- Same threshold directly on trace-preserving binary tensors.
The upper bound uses TNLean's general matrix theorem.
The lower bound uses only QICLean's explicit coherent reset. -/
theorem binary_maximum (hD : 2 ≤ D) :
    IsGreatest {k : ℕ | ∃ A : Bool → Mat D, Kraus.IsTP A ∧
      IsLeast {n : ℕ | 0 < n ∧ Function.Injective (amplitudes A n)} k} (D ^ 2 - D + 1) := by
  constructor
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show D ≠ 0 by omega)
    have hd : 0 < d := by omega
    rw [show (d + 1) ^ 2 - (d + 1) + 1 = d * (d + 1) + 1 by
      rw [pow_two, Nat.add_mul, one_mul, Nat.add_sub_cancel]]
    refine ⟨Kraus.shiftReset d, Kraus.shiftReset_isTP hd,
      ⟨Nat.succ_pos _, (span_iff _ _).mpr (Kraus.shiftReset_wordSpan_eq_top hd)⟩, ?_⟩
    intro n hn
    rw [← Kraus.shiftReset_wielandtIndex hd]
    exact Kraus.wielandtIndex_le_of_wordSpan_eq_top_of_isTP _ (Kraus.shiftReset_isTP hd)
      ((span_iff _ _).mp hn.2)
  · rintro k ⟨A, _, hk⟩
    exact hk.2 ⟨Nat.succ_pos _, full_at_every_length hD A hk.1.1 hk.1.2 le_rfl⟩

end BoundaryAudit
```

</details>

### Reproduction

The [original TNLean PR head](https://github.com/LionSR/TNLean/commit/3f6f7d93201f600e4d82e7ac681a51ebc9a5aab8)
uses QICLean `1260cbc36562bf020e3b7d315ac9a597fdf39ef1`, before the
coherent reset entered QICLean. The full check above uses
[TNLean `7ca94d5`](https://github.com/LionSR/TNLean/commit/7ca94d587a7cdc49d73387649133ca175acdd921),
which pins [QICLean `b377c35`](https://github.com/LionSR/QICLean/commit/b377c35bc73a54198eeb635bb6d02d31f84430dd).
Both use Lean 4.38.0-rc1. The two upper-bound statements, the maximum
and the word conventions agree across the pins. The short-word proof
on the later pin reuses an eigenvector lemma in place of a local copy.

With this file saved as `$note` (an absolute path), run the following
from the indicated TNLean checkout with its dependencies installed.
These checks do not introduce a TNLean dependency into QICLean.

```bash
set -eu
test "$(git rev-parse HEAD)" = 7ca94d587a7cdc49d73387649133ca175acdd921
scripts/lake_build_locked.sh \
  TNLean.MPS.Examples.Wielandt.CompanionChannel \
  TNLean.MPS.Transfer.Primitivity.Growth.Companion \
  QICLean.Kraus.Wielandt.ExactLength.ShiftReset
out=$(mktemp -d "$PWD/.lake/word-audit.XXXXXXXX")
awk '/^```lean$/{p=1; next} p && /^```$/{exit} p' "$note" > "$out/SourceMain.lean"
lake env lean -R "$out" -o "$out/SourceMain.olean" "$out/SourceMain.lean"
export LEAN_PATH="$out:$(lake env printenv LEAN_PATH)"
"$(lean --print-prefix)/bin/leanexport" SourceMain -- \
  MPSTensor.WordGrowth.full_companion \
  MPSTensor.WordGrowth.matrix_full_companion \
  MPSTensor.isGreatest_iIndex \
  MPSTensor.isGreatest_wielandtIndex \
  MPSTensor.CompanionWielandt.indices_eq \
  Kraus.IsNormal.isNBlkInjective_of_wordSpanBound_le \
  BoundaryAudit.span_iff BoundaryAudit.matches_index \
  BoundaryAudit.source_maximum BoundaryAudit.full_at_every_length \
  BoundaryAudit.binary_maximum > "$out/words.ndjson"
lake check --paranoid --from-export "$out/words.ndjson"
```

To check the original PR, change the commit assertion, omit the
`ShiftReset` build target and import, and omit `binary_maximum` (including
its docstring) from the Lean code and export list. The remaining boundary-map checks
use only declarations already present at the original pin.

In both versions we verified that the export contained a theorem
declaration for every requested name. Both builds and the checks of the
source maximum passed. The original export contained 53,634 declarations
and the later export, including the binary check, contained 53,951.
The only axioms were `propext`, `Classical.choice` and `Quot.sound`.
The standard Lean kernel, the paranoid kernel, `con-leche` and `con-ron`
accepted the exports. Our Linux runner needed a `COMPARATOR_BWRAP` wrapper
to split the single argument `--cap-drop ALL` into two arguments and mask
all of `/run` where `/run/user` was absent. Both reports recorded
`sandboxed: true`. These checks cover the stated Lean results and their
transitive dependencies. They do not certify every line of the alternative
exposition above or unrelated parts of either library.
