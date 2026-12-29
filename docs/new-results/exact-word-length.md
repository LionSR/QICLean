# How long can a primitive channel retain a missing direction?

Consider a channel on $D\ge 2$ levels with Kraus operators $K_i$, and write
$S$ for their linear span. The space $S^k$ consists of linear combinations
of products of **exactly** $k$ letters. There are two operational tests.

* The first strictly positive power $q$ sends every nonzero positive input to
  a full-rank output. Equivalently $S^k v=\mathbb C^D$ for every $v\ne0$.
* The injectivity length $i$ is the first $k$ with $S^k=M_D$. Equivalently
  the channel applied $k$ times to one half of a maximally entangled pair
  has a positive definite Choi matrix. The same product span tests whether a
  block of $k$ sites of a matrix product state resolves all virtual matrices.

For primitive quantum channels the worst possible values obey

$$
D^2-D+1\ \le\ \max q\ \le\ \max i\ \le\ D^2-1.
$$

**Both maxima are exactly $D^2-D+1$ if the Kraus span contains a rank-one
matrix.** The same upper bound holds for all-singular spans and for
$S=\mathcal A A$ with $\mathcal A$ a unital algebra and $A$ invertible.
The latter includes projective measurement after a unitary, with any
outcome ranks. We do not claim sharpness for the all-singular case or for
orthogonal projective measurements. The example below has a rank-one
letter, an invertible combination and a nonorthogonal idempotent.

[Cirac, Garre-Rubio and Pérez-García, Question 2](https://arxiv.org/pdf/1903.09439)
asks for the worst $q$. [Shitov, Question 2](https://rxiv.org/pdf/2308.0028v1.pdf)
asks for the optimal exact word bound. The general upper bound here improves
the [published $D^2+2D-3$ bound](https://doi.org/10.1007/s00023-026-01728-6)
by $2D-2$. The unrestricted bounds leave an additive gap of $D-2$.
In dimension three an [independent Lean proof](https://www.trureturing.org/research/shitov-2023-size-three-exact-word-length/)
already gives the exact word bound seven.
The argument for $i$ works for any matrix space over any field.
The all-singular and rank-one special cases use an infinite field.

## A coherent reset with classical population dynamics

Put $d=D-1$. In the basis $e_0,\ldots,e_d$ take $A e_j=e_{j-1}$ for
$j>0$, $A e_0=0$ and $B=(I-A)e_d e_0^*$. Use Kraus operators $A,B/\sqrt2$.
The input supports are complementary and the reset has unit norm after
normalization. The sum $C=A+B$ is invertible, and $BC^{-1}$ projects onto
the reset line along $\operatorname{im} A$. Hence $SC^{-1}$ is an algebra.

Each row of each letter has at most one nonzero entry. Consequently the
diagonal of the output depends only on the input diagonal. The level drops
deterministically until zero, where it jumps to $d$ or $d-1$ with equal
probability. The matrix-unit channel with that stochastic matrix has the
same populations on **every input at every time**. Its indices are both
$d^2+1$, the classical Wielandt exponent. The coherent channel has
$q=i=d(d+1)+1$, a delay of $d$ steps invisible in those populations.

Here is the mechanism. Set $\Gamma=\langle d,d+1\rangle$ for the additive
monoid of return lengths. A nonzero word with a reset reduces to a nonzero
multiple of $A^a B A^b$ at length $a+1+b+t$, $t\in\Gamma$, since

$$
B A^s B=(\delta_{s,d}-\delta_{s+1,d})B,\qquad
A^{d-j} B A^b=(I-A)E_{jb}\quad(0\le j,b\le d).
$$

Every such padding is possible. At length $d(d+1)+1$, all $D^2$ displayed
basis elements occur because every integer at least $d(d-1)$ lies in
$\Gamma$. One step earlier the entry $(0,d)$ after left multiplication by
$(I-A)^{-1}$ would require the gap $d(d-1)-1$ (negative for $d=1$).
Pure shift words have already vanished. Thus every word sends $e_d$ into
the hyperplane of coordinate sum zero. Even strict positivity fails there.

In the measured process the final jump can use **either** output separately.
For input $b$ and output $j$, jumping to $d$ needs
$t=d^2-d+j-b$ units of padding at length $d^2+1$. For $b\le j$ this is
above the gap. For $b=j+1$ jump to $d-1$, saving one unit.
For $b>j+1$ put $r=d+j-b$, so $0\le r\le d-2$ and
$t=(d-2-r)d+r(d+1)$. At $d^2$ the path from $d$ to $d$ would still
require the gap. The stochastic embedding in
[Sanz et al., Proposition 2](https://arxiv.org/pdf/0909.5347) gives both indices.

The two return lengths also appear in
[Yi Yu, Theorem 1.2](https://doi.org/10.5281/zenodo.24562446), which already
gives the lower bound for exact word length over every field for $D\ge3$.
The trace-preserving realization above proves the same lower bound for
strict positivity and isolates the effect of coherence.

At $D=2$ the unital trace adjoint is $E(X)=\operatorname{diag}(u^*Xu,X_{00})$
with $u=(e_1-e_0)/\sqrt2$. It is completely positive, hence $2$-positive
and Schwarz. For $p$ projecting onto $(e_0+e_1)/\sqrt2$,
$E(p)=E_{11}/2$ and $E^2(p)=E_{00}/4$, yet $E^3$ is strictly positive.
This contradicts the bound $2(D-1)^2$ in
[Ekblad, version 3, Theorems A and B](https://arxiv.org/pdf/2504.21638v3)
at $D=2$. The [separate calculation](../paper-gaps/ekblad26_qubit_index.tex)
explains why equal ranks do not imply equal weights in a faithful state.

## Counting rows along a cycle

Let $S^N=\operatorname{End}(V)$ for some $N>0$. For a map $P$ of rank $a>0$,
suppose $PX=TP$ with $X\in S^r$, $r>0$, and $\operatorname{im}PX=\operatorname{im}P$.
Then $T$ acts invertibly on $\operatorname{im}P$ and
$T(PS^j)\subseteq PS^{j+r}$. Equality would propagate by right multiplication.
Since a full power exists, dimension increases strictly until $PS^j$ contains
every map into $\operatorname{im}P$. Starting from $P$ costs at most
$r(Da-1)$ letters. If $P\in S^e$, at most $D-a$ additional letters on the left
suffice, since $(\mathbb F I+S)^{D-a}\operatorname{im}P=V$ when the identity is adjoined
to the span. Shorter terms are padded on the right.

For the general bound, order a basis of $S$. Use Shitov's lexicographic
basis of words at fixed length, keeping a word when it adds a new direction.
For a prefix $w$ let $\pi_w$ quotient out the columns of earlier equal-length
words. Its contribution is $P_w=\pi_w A^w$, of rank $a_w$.
With at least $N$ letters remaining, a prefix occurs precisely when
$P_w\ne0$. At a fixed length these ranks sum to at most $D$.

In basic words of length $N+D$ take the first position $h$ at which every
prefix has a unique next letter. Such a position exists below $D$, since
each earlier split increases the number of prefixes. Thus there are
$m\ge h+1$ prefixes. Write the unique extension $wa=bv$. The shift
$w\mapsto v$ stays among these prefixes. The map $\pi_w A_b$ kills the
columns before $v$ and descends to $T$ with $P_w A_a=T P_v$. This uses
all of $\operatorname{im}P_w$, since the unique extension accounts for
every basic word starting with $w$. Ranks cannot decrease along the shift.

After $t$ steps a path enters a cycle of length $r$ with constant rank $a$.
The cycle gives the return above. Transporting back along the path costs $t$
letters. Each prefix contribution is therefore full by

$$
h+t+r(Da-1)\le D^2-1,
\qquad t+r\le m,\quad m+r(a-1)\le D.
$$

If $r<m$, the same expression is at most $D^2-D+1$. At any common
sufficient length, lift through the column quotients in lexicographic
order to obtain all matrices.

## Three ways to gain the remaining $D-2$ steps

**A singular first letter.** Put a singular $B\in S$ first. If $B$ is
not nilpotent, the constant prefix is a fixed point. A single cycle would
have only one vertex and $h=0$, forcing $B$ to be invertible. Alternatively,
suppose $0\ne x\in\ker B$ and $Sx\subseteq\operatorname{im}B$.
At the first prefix $v$ whose cumulative columns contain $x$, the vector
$\pi_v x$ is nonzero in $\operatorname{im}P_v$. Every incoming $T$ kills
it, since the first letter either is $B$ or has $B$ before it.
This forces a strict rank increase on that edge, impossible on one cycle.

If all of $S$ is singular, choose $B$ of maximum rank. For each $C\in S$,
$C\ker B\subseteq\operatorname{im}B$. Indeed, if $Cx$ lies outside the
image, project away from that line and invert $B$ on a complement of its
kernel. Outside finitely many $t$, $C-tB$ still has the original rank after
projection and also hits $Cx$, a contradiction. This is the vanishing block
of [Flanders' bounded-rank argument](https://doi.org/10.1112/jlms/s1-37.1.10).

**A rank-one reset.** Let $B\in S$ have range $\mathbb F u$.
If $BXB\ne0$ for some $X\in S^j$, $j\le D-2$, use the return $XB$
to obtain length $D+(j+1)(D-1)$. Otherwise
$U_j=\sum_{a=0}^j S^a u$ forms a complete flag with $U_{D-2}=\ker B$,
since there is no proper invariant subspace. Choose $C\in S$ advancing
every step of the flag by avoiding a finite union of proper subspaces.
Then $V=\mathbb F u+C\ker B$. Subtract a multiple of $B$ from $C$ to
make the result $J$ singular without disturbing the flag. In detail, take
$Bx=u$ and write $Cx=t u+Cy$ with $By=0$. Then $(C-tB)(x-y)=0$.

Only nilpotent $J$ remains. The basis $u,Ju,\ldots,J^{D-1}u$ makes $J$
a shift. Scale $B$ to send its last vector to its first, and let $P=J+B$.
Then $P^D=I$. The $D$ coordinate projections $P^aBP^{D-1-a}$ all lie in
$Y=S^{D-1}P$, since their sum is $I$ and only the last lacks a visible
right factor $P$. If $Y$ preserves a proper nonzero subspace, some
$P^{D-1}C$ with $C\in S$ fails to preserve it, since $S^D=Y(P^{D-1}S)$
generates the full algebra. The $D$ rotations $P^aCP^{D-1-a}$ are then
independent modulo the diagonal. A first dependence would persist under
conjugation by $P$ and force the last to preserve the subspace. Thus
$\dim S^D\ge2D$ and strict growth via $P$ suffices.

Otherwise each $D-1$ letters increase the dimension of any proper nonzero
vector span $W$. Equality would give $W'=S^{D-1}W=P^{-1}W$ and $YW'=W'$.
After $(D-1)^2$ letters every basis vector spreads fully. The projections
in $S^D$ isolate every column, giving length $(D-1)^2+D$.

**An algebra times an invertible matrix.** Put
$L=[A,\operatorname{End}(V)]$ and $C_j=S^j\cap L$ for an invertible $A\in S$.
Then $C_j A\subseteq C_{j+1}$ and $[A,S^j]\subseteq C_{j+1}$.
Equality in the first inclusion forces $A S^j\subseteq S^j A$.
For $j>0$, if $S A^{-1}S\subseteq S$, this gives
$S^{j+1}=S A^{-1}(A S^j)\subseteq S^j A$, contradicting strict growth
before fullness. Thus the threshold is at most $1+\dim L\le D^2-D+1$.

For the last inequality let $Z$ be the centralizer and take $x\ne0$.
Set $U=Zx$. The kernel of evaluation at $x$ contains all intertwiners
$V/U\to V$ precomposed with the quotient. Their dimension is at least
that of the centralizer on $V/U$. Indeed, postcomposition with the quotient
intertwines the two commutator maps and surjects on cokernels. For an
endomorphism nullity equals cokernel dimension. Induction gives
$\dim Z\ge\dim U+\dim(V/U)=D$.

## Verification

Run the following commands at the repository root.

```sh
lake build QICLean.Kraus.Wielandt.ExactLength.Populations
python3 docs/conjectures/wielandt_shift_reset.py
```

The [integer check](../conjectures/wielandt_shift_reset.py) independently
computes the spans for dimensions two through eight. It also checks the
missing direction, measured exponent and qubit witnesses. The proofs have
no finite-size cutoff.

| Lean entry point | Source |
|---|---|
| `Kraus.wielandtIndex_le_sq_sub_one`, `Kraus.wielandtIndex_le_of_rank_one`, `Kraus.wielandtIndex_le_of_pvm` | [Kraus](../../QICLean/Kraus/Wielandt/ExactLength/Kraus.lean) |
| `IsChannel.positivityImprovingIndex_le_sq_sub_one`, `Kraus.exists_qubit_unital_schwarz_index_three` | [Strict positivity](../../QICLean/Kraus/Wielandt/ExactLength/StrictPositivity.lean) |
| `Kraus.shiftReset_wielandtIndex`, `Kraus.shiftReset_has_rank_one` | [Shift and reset](../../QICLean/Kraus/Wielandt/ExactLength/ShiftReset.lean) |
| `Kraus.shiftReset_diag_mapLM_pow`, `Kraus.shiftReset_population_delay` | [Populations](../../QICLean/Kraus/Wielandt/ExactLength/Populations.lean) |
| `Wielandt.matrixSpan_pow_eq_top_of_sq_sub_one`, `Wielandt.matrixSubmodule_pow_eq_top_of_singular` | [Matrices](../../QICLean/Kraus/Wielandt/ExactLength/Matrix.lean) |
