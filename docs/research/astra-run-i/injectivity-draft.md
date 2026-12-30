# Working argument for the sharp complex injectivity bound

**Status.** Research draft, awaiting an independent check of the reductions, then formalization. The certified theorem in PR 1739 concerns strict positivity. This note studies the stronger full matrix-span question.

Let $V$ be complex of dimension $n\ge2$, $S\subseteq M=\operatorname{End}(V)$ a linear subspace, $W_i=S^i$ the span of exact products. Assume $W_N=M$ at a positive length. Then $W_j=M$ at every $j\ge N$ and there is no proper nonzero common invariant subspace. Write $k=n^2-n+1$ and assume for contradiction that $W_k\ne M$. The following ingredients already have Lean proofs in PR 1739.

* The index is at most $n^2-1$. In particular $n\ge3$.
* The all-singular case, any singular nonnilpotent letter, a rank-one letter, a singular letter $J$ with $0\ne x\in\ker J$ and $Sx\subseteq\operatorname{im}J$, and a space of the form $\mathcal A A$ for a unital algebra $\mathcal A$ and a unit $A$ are all excluded.
* Fix any invertible $A\in S$. The $W_i$ increase strictly in dimension before fullness. On any $A$-invariant $a$-dimensional subspace they span all maps to $V$ by $i=na-1$. The transpose statement holds too.
* For $A,B\in S$ similar and invertible, $L(T)=BT-TA$ has rank at most $n^2-n$. (Use the centralizer bound.) The spaces $C_i=W_i\cap\operatorname{im}L$ obey $C_i A+L(W_i)\subseteq C_{i+1}$, with a strict dimension increase unless $BW_i=W_i A$. This follows by cancelling $A$ on the right. In particular there is such an equality for some $1\le i\le k$.

## 1. Forcing a trace obstruction

Let $i>0$ be minimal with $A W_i=W_i A$ for every invertible $A\in S$. Such an $i\le k$ exists by the previous paragraph applied to $B=A$ and finite polynomial avoidance. The inclusion $A W_i A^{-1}\subseteq W_i$ is closed on the open set of units and hence holds everywhere there if it holds generically.

Choose a multiple $j$ of $i$ with $k/2<j\le k$. Put $m=k-j$, $E=W_j^\perp$ under the trace pairing. Then $E$ is stable under conjugation by every unit letter. Fix $0\ne F\in W_k^\perp$. For any $A$ as above, $\ker F$ cannot contain a nonzero $A$-invariant subspace. Otherwise the row space of $F$ lies in a proper invariant subspace of the dual, contrary to restriction at $k$. The same holds for the transpose. Also $W_s F W_{m-s}\subseteq E$ for $0\le s\le m$. No nonzero element of $E$ may have image in an $A$-invariant subspace of dimension $a$ with $na\le j+1$, again by restriction.

### Case $m\ge n-1$

If $A$ has unbounded power condition numbers, normalize its positive and negative powers on the same subsequence to get nonzero commuting-with-$A$ limits $P,Q$ with $PQ=QP=0$. Then $P E Q\subseteq E$ by closedness. Transpose if necessary to arrange $a=\operatorname{rank}P\le n/2$. We have $FQ\ne0$. A nonzero left eigenvector in the row space of $P$ spans every row by right multiplication with $W_m$. Hence $P W_m FQ\ne0$. This forces $j+1<na$. Since $2j>k$, necessarily $n=2a$, $\operatorname{rank}Q=a$, $n\ge6$, $j+1\ge n(a-1)$ and $m\ge 2n-1+n-a$.

Choose two independent rows $f,g$ in the row space of $P$ with $\langle f\rangle$ and $\langle f,g\rangle$ invariant under $A$ on the right. Write $f=uP$, $g=vP$. The hyperplane $\ker u\cap\operatorname{im}P$ is invariant. For any row $w$, choose $X\in W_{2n-1}$ with $fX=0$ and $gX=w$. This uses the transpose restriction bound. For each $Y\in W_{m-2n+1}$ the matrix $P X F Y Q$ belongs to $E$ and has image in that hyperplane, so vanishes. Thus $w F Y Q=0$ for all $w,Y$. But $W_{m-2n+1}\operatorname{im}Q=V$ because $\operatorname{im}Q$ is invariant under $A$, and its successive images by $S$ increase until fullness. A contradiction.

It follows that all unit letters have eigenvalues of a single modulus in this case.

### Case $m<n-1$

Any eigenvector $T\in E$ of conjugation by $A$ has $A$-invariant image, hence rank at least $n-1$. If its weight $\beta$ has modulus different from one, it has rank exactly $n-1$, and the eigenvalues of $A$ are a single geometric progression of ratio $\beta$. Indeed $A$ on $\operatorname{im}T$ is similar to $\beta A$ on $V/\ker T$, so deleting one eigenvalue each from the multiset and its $\beta$-multiple makes them identical. The finite chain is forced by $|\beta|\ne1$.

If all weights have modulus one and $A$ has distinct spectral moduli, then $R=Z(E)$ contains a nontrivial idempotent. The spectral projections by modulus commute with all of $E$, as the generalized weight spaces of conjugation of modulus one preserve the corresponding groups of generalized eigenspaces.

We need a structural fact. If $R$ is any unital algebra normalized by every unit letter, put $R'=Z(R)$. Then either $R$ or $R'$ consists of scalars. To see this, first note that $Y Z\ne0$ whenever $0\ne Y\in R$ and $0\ne Z\in R'$. Otherwise take a simple $R$-module $U\subseteq\operatorname{im}Z$. It is killed by $Y$. Products $g$ of $N$ unit letters span $M$, so the simple modules $gU$ span $V$. Extract a direct sum of finitely many of these, say the $g_d U$. Any $gU$ projects nontrivially and hence isomorphically to one summand. It is therefore killed by some $g_d Y g_d^{-1}$. Finite polynomial avoidance on the $N$ unit letters makes this impossible, as each exceptional condition is proper by spanning.

For $X\in S A^{-1}$, the family $1+tX$ normalizes $R$ and $R'$ at all but finitely many $t$. Taylor expansion at $0$ gives $[X,Y],[X,Y]X\in R$ and $[X,Z]\in R'$. Hence $[X,Y][X,Z]=0$, so $X$ centralizes one of $R,R'$. By linearity all of $S A^{-1}$ centralizes one of them. On this algebra every unit letter acts by the same conjugation as $A$. Products of $N$ such letters span $M$ and act as $A^N$, so the algebra is scalar. This proves the fact. Applied to $R=Z(E)$ with a nontrivial idempotent, it gives $E\subseteq R'=\mathbb C I$.

### Excluding bounded projective spectra

If the scalar conclusion has not arisen, every unit letter has either a single spectral modulus or the geometric form above. In the geometric case $\operatorname{tr} A\ne0$. All singular letters are nilpotent, so the determinant on $S$ must equal a constant times the $n$th power of the trace. On the affine trace-one slice it is a nowhere-zero polynomial and therefore constant. Consequently there are only finitely many possible geometric ratios, by the nonconstant rational function
$$
\frac{(1+\beta+\dots+\beta^{n-1})^n}{\beta^{n(n-1)/2}}.
$$
Thus $|\operatorname{tr}(A^r)|^n/|\det A|^r$ is bounded for every fixed $r$ over all unit letters. The pencil argument from the sharp vector bound now gives a contradiction. Choose a unit $A$ and choose $B$ with $B W_t\not\subseteq A W_t$ for every $1\le t\le k$ by strict growth and finite avoidance. On the pencil $A+zB$ the rational trace ratios without absolute values are bounded wherever defined and hence constant. Infinitely many members scaled to determinant one have the same characteristic polynomial by Newton identities, hence infinitely many are similar by Jordan form. Using a fixed representative $C$, two distinct parameters satisfy $(A+z B)W_t=W_t C$ for the same $t$ by the Sylvester count. This contradicts the choice of $B$.

We conclude that $E=\mathbb C I$. As $F W_m\subseteq E$ and $A^m$ is invertible, $m=0$. This holds for any such multiple $j$. If $i<k$, the largest such multiple must be $k$, and then $k-i>k/2$ is another since $k$ is odd. Hence $i=k$ and $W_k$ is the traceless hyperplane.

## 2. The slow-growth regime

For generic invertible $A\in S$, the commutator spaces $C_i$ increase strictly for $1\le i<k$. Thus $\dim C_i=i-1$ for $1\le i\le k$, which implies $\dim[A,W_i]\le i$ for $i<k$.

For every unit $A$ and $1\le i<n$, the only elements of $W_i$ commuting with $A$ are multiples of $A^i$. Suppose $Y=A^{-i}T$ is nonscalar with $T\in W_i$ commuting with $A$. If $d\ge2$ is the degree of the minimal polynomial of $Y$, a polynomial of degree $d-1$ gives a nonzero map of rank $p\le n/d$. Indeed, dividing the minimal polynomial by a single linear factor selects one rank per longest Jordan block for that eigenvalue. Some choice works by summing the largest block sizes times their counts. Multiplying this polynomial in $Y$ by $A^{(d-1)i}$ gives a rank-$p$ element of $W_{(d-1)i}$ commuting with $A$. As $(d-1)(n-1)+n^2/d-1\le k$ for $2\le d\le n$ by convexity in $d$, the restriction bound on its image contradicts $\operatorname{tr}(W_k)=0$.

Consequently
$$
\dim W_i=i+1\qquad (0\le i<n).
$$
In particular $\dim S=2$. A quadratic relation exists. Unless the relation is a square $C^2=0$, choose a basis with a mixed leading monomial. Indeed choose a covector $\ell$ with $(\ell\otimes\ell)$ vanishing on the relation but $\ell\otimes\mathrm{id}$ nonzero there. This is possible for an invertible tensor by a root of the quadratic form, and for a rank-one non-square by annihilating the second factor only. Rewriting forbids the leading ordered pair at all lengths, giving $\dim W_t\le t+1$ for all $t$. This contradicts $\dim W_k=n^2-1>k+1$ when $n\ge4$. We handle $n=3$ separately.

For any invertible $A\in S$ and independent $C\in S$, $X=C A^{-1}$ is diagonalizable with at least three eigenvalues. A defective eigenvalue gives a singular letter $J=C-\lambda A$ with a nonzero $x\in\ker J$ satisfying $A x\in\operatorname{im}J$. Two eigenvalues or fewer make $S A^{-1}$ a unital algebra. Thus there are at least three distinct singular directions. For $n=3$ they are nilpotents. The polynomials $\operatorname{tr}A$ and $\operatorname{tr} A^2$ vanish at three directions, hence identically. Every unit has three distinct eigenvalues differing by cube roots of unity. This is already excluded by the bounded projective spectra argument. We may suppose $n\ge4$.

## 3. Two nilpotent letters

Take the square-zero $C$, an invertible $A$ independent of it, and write $U=\operatorname{im}C$, $p=\dim U\ge2$. Let $r\ge2$ be minimal with $H=C A^{r-1} C\ne0$. It exists by irreducibility. The spaces $U,A U,\ldots,A^{r-1}U$ are independent. Indeed $X=C A^{-1}$ is invertible on $U$ and kills $A^i U$ for $1\le i<r$. Apply $X$ then cancel $A$ successively. The transpose statement gives independence of the corresponding row spaces. Thus $rp\le n$ and $r+1<n$.

For generic invertible $A$, $W_{r+1}$ has basis $A^{r+1}$ and $F_i=A^i C A^{r-i}$, $0\le i\le r$. Indeed $A W_j+W_j A=W_{j+1}$ through $j=r$ by dimension and the absence of normalization before $k$. Here $r,H$ are unchanged on replacing $A$ by $A+tC$. We claim $H$ has nonzero $A^{r+1}$ coefficient. If $H=\sum c_i F_i$, the independence of the rows for $1\le i\le r$ and the inclusion of the image of $H-c_0 F_0$ in $U$ force $A^i U=U$ for each nonzero $c_i$ with $i>0$. Only $i=r$ is possible, but that would keep the orbit of $U$ periodic under $S$ since $C A^j U=0$ for $0\le j<r-1$. If $H=c_0 F_0$ then the row space of $C$ is invariant under right multiplication by $A^r$, giving the same contradiction on transposing.

Thus $H,F_0,\dots,F_r$ are a basis. Write
$$
A^{r+1}=d H+\sum_{i=0}^r e_i F_i.
$$
Put $A_t=A+t C$, $F_i(t)=A_t^i C A_t^{r-i}$. Only the end terms $F_0,F_r$ change, each by $tH$, and
$$
A_t^{r+1}=(d-t(e_0+e_r)-t^2)H+\sum_{i=0}^r(e_i+t)F_i(t).
$$
Choose a root of the quadratic coefficient and call $J=A_t$. If $J$ were invertible, right normalization would give $I=\sum_i (e_i+t) X_i$ with $X_i=J^i C J^{-i-1}$. We have $X_i X_j=0$ for $0<j-i<r$. Sandwich by $X_1$ to get $X_1^2=(e_1+t)X_1^3$, impossible with two distinct nonzero eigenvalues.

Thus $J$ is singular and nilpotent. We show $J^{r+1}=0$. Otherwise $J^r C$ is nonzero on $\ker J$ since $V=J V+C\ker J$ by the excluded crossing. Evaluating the relation on $\ker J$ gives $e_r+t=0$ and similarly $e_0+t=0$ by transposing. The remaining terms have independent rows, so the image of $J^{r+1}$ is the direct sum of the $A^i U$ for nonzero coefficients with $1\le i\le r-1$. This nonempty sum is $J$-invariant, and $J A^i U=A^{i+1}U$ for $i<r-1$. It must include $A^{r-1}U$. Consequently $A^r U\subseteq\sum_{i=0}^{r-1} A^i U$. That sum equals $V$ by irreducibility. But then $\operatorname{im}J\subseteq\sum_{i=1}^{r-1} A^i U$ has codimension at least $p$. As $C$ has rank $p$ and $J+t'C$ is a unit for some $t'$, the determinant on this line is a nonzero monomial. This contradicts the three singular directions.

The letters $J,C$ therefore satisfy $J^{r+1}=0$ and $C J^i C=0$ for $0\le i<r-1$. The allowed bi-infinite words have gaps $r,r+1$ between successive $C$'s.

## 4. A graph of two return lengths

For $a<b$ coprime, let $h=a+b-2$, $l=h+2$. Use a directed overlap graph whose vertices are admissible words of length $h$ and whose edges are their one-letter extensions. Suppose the graph consists of two simple loops of lengths $a,b$ with a single shared vertex $v$ and no other intersections. Any finite word outside this language has zero matrix. For $a=r,b=r+1$ the preceding gap condition gives exactly this picture with $v=J^{r-1}C J^{r-1}$. The two loops have letter counts $p,q$ of $C$ satisfying $|a q-b p|=1$, initially $p=q=1$. The unique left and right branching vertex $v$ has nonzero matrix, since all sufficiently long paths contain it. When referring to the language we allow a formally admitted word to have zero matrix.

Factor the matrix of $v$ as $P Q$ with $Q:V\to U$ surjective and $P:U\to V$ injective. Let $R,T$ be the strings appended on the two loops starting at $v$. Since $vR$ is a prefix times $v$, one has $Q R=N Q$ for a map $N$ on $U$. Similarly $Q T=M Q$. Every product $Q X P$ for a word $X$ is spanned by words in $N,M$ because $v X v$ either vanishes or returns to $v$ by an ordered sequence of loops. Thus $N,M$ generate $\operatorname{End}(U)$ and have no common nontrivial invariant subspace.

Every word of nonzero trace gives a closed walk, because repetitions of all lengths have nonzero matrix and hence are allowed. Thus at degree $0<d<ab$ every word with nonzero trace has the same number of occurrences of $C$ by coprimality. The trace of $(J+t C)^d$ is a monomial. Some $t_0\ne0$ makes $B=J+t_0 C$ nilpotent, so this monomial is identically zero. Newton identities applied to a unit then give $n\ge ab>l$.

Also $M$ is singular. Partition the length-$b$ paths ending at $v$ according to the last loop. Summing the corresponding products at the letter $B$ gives
$$
B^b P=t_0^p B^{b-a} P N+t_0^q P M.
$$
Indeed the last $a$ or $b$ prefixed letters give precisely one traversal of the appropriate loop, and for the short loop the earlier $b-a$ letters are unrestricted in the sum. The prefix and suffix of the same closed walk have equal counts, as both descriptions include the shared word $v$. If $M$ were invertible, applying the largest power of $B$ that does not kill $P$ would be a contradiction. Thus $\dim U>1$ if $M\ne0$, and in that case $M,N$ have neither a common kernel nor a proper joint span of images.

There are $l$ admissible words of length $h+1$, which form a basis of $W_{h+1}$, and $l+2$ of length $l$, which must satisfy exactly one linear relation. The four two-edge paths centered at $v$ give the words $J v J,J v C,C v J,C v C$. Continuing around the same loop corresponds to the equal-letter endpoints, initially by inspection, and this property will be preserved. Denote the two same-loop words by $E_a,E_b$. Their matrices vanish exactly when $N^2,M^2$ vanish respectively, in the sense of occurrences in arbitrary contexts. Indeed a path through the center of one of these words traverses that loop twice once extended sufficiently far in both directions. Every word can be extended on both sides by arbitrary lengths without all extensions vanishing, using the invertible letter.

The other $l$ words of length $l$ are the rotations of the mixed periodic word from one traversal of each loop. They have distinct length-$(l-1)$ prefixes, one per edge. In particular $J v C$ and $C v J$ are lexicographic extremes among these rotations. One proof uses the shift $d$ from $J v C$ to $C v J$. The circular string and its shift differ only at positions $0,l-1$ with opposite changes. The shift generates the entire cycle since otherwise the orbit sums would disagree. Starting at any position other than zero, the first change compared with its shift is at $l-1$. The lexicographic comparisons are therefore monotone except at zero.

A relation supported entirely on mixed rotations is impossible. At least one of the switches has a nonzero coefficient. Otherwise each term is obtained by the unique allowed extension of a distinct length-$(l-1)$ prefix, so independence follows by multiplying the basis by an invertible letter. Choose the order of the two letters so that a switch with nonzero coefficient is the largest rotation. Rewriting reduces the lexicographic order inside any context. Words avoiding that transition can change loops at most once. At length $s\ge h+1$ there are at most $a+b$ words staying on a loop and at most $s-h-1$ words with a switch, one for each internal position. Therefore $\dim W_s\le s+1$, contradicting $\dim W_k=n^2-1$.

It remains to show that a relation at length $l$ with a nonzero coefficient on a same-loop word forces that word's matrix to vanish. The next section does this by examining both contexts.

## 5. Separating the two same-loop words

Surround a length-$l$ relation on both sides by arbitrary admissible words of length $h$. The resulting paths have $L=2a+2b-2$ edges and fixed initial and final states. Let $u$ be the distance from the initial state to the first visit to $v$ and $w$ the distance after the last visit to $v$ before the final state, both zero when already at the shared state. Complete loops between them have total weight $L-u-w$. If this has a unique representation by loop counts, all paths here have the same letter counts. The two same-loop words differ in count from the mixed rotations by $+1$ and $-1$, since the four central words differ only at their endpoints. Thus any same-loop word with nonzero coefficient vanishes in such a context. If $L<ab$, this applies to every context and proves the assertion.

If $L\ge ab$, either $(a,b)=(3,4)$ or $a=2$. In the first case ambiguity requires $u=w=0$, with either four short or three long loops. The center of the length-$l$ word is at edge time $h+1=6$. Only the short-loop word can occur at the center in an ambiguous context, and it must have two successive short loops on each side of the center. If its coefficient is nonzero, an occurrence of two short loops immediately preceded by a long one has zero matrix in every sufficiently extended context. In particular $M N^2=0$. Then $\operatorname{im}N^2$ is invariant under $N,M$, so $N^2=0$ unless $M=0$, a case in which the other word already vanishes.

For $a=2$ and odd $b\ge5$, $L=2b+2$. Ambiguity is possible only for $u+w=2$ with $b$ short loops or two long loops, or $u=w=0$ with $b+1$ short loops or two long and one short. The common center occurs at time $b+1$. For the short-loop word to occur with ambiguity, only short loops are possible between the first and last visits to $v$. In particular at least $(b-1)/2\ge2$ short loops must precede the center. This gives the same $M N^2=0$ contradiction if the short-loop word has nonzero coefficient and both words are nonzero.

For the long-loop word choose the surrounding states one edge before and after $v$, so $u=w=1$. Between visits the alternatives are $M^2$ and $N^b$. The first has the long-loop word at its center, and the second always has the same mixed rotation there. Complete the surrounding loops on the left and right, independently choosing either loop on either side. If the long-loop word has nonzero coefficient, the relation yields
$$
D(M^2-c N^b)F=0\qquad(D,F\in\{N,M\})
$$
with the same $c$ for all four choices. Common kernel and image span imply $M^2=c N^b$. The latter commutes with both generators, so is scalar. It must be zero since $M$ is singular.

For $(a,b)=(2,3)$ we are in the initial graph. Use the factorization $C=P Q$ on the original reset image, so $Q P=0$. Put $P_i=J^iP$, $Q_i=Q J^i$, $N=QJP$, $M=QJ^2P$. These are the same loop matrices as above by factoring the vertex $JCJ=P_1 Q_1$. Both factors have full intermediate rank by the directness argument at $r=2$. The seven terms of any relation are
$$
x P_2 Q_2+\sum_{i=0}^2 y_i P_i N Q_{2-i}
+\sum_{i=0}^1 z_i P_i M Q_{1-i}
+c P N^2 Q=0.
$$
Sandwich by $Q,P$ to obtain $x M^2+y_1 N^3=0$. If $x\ne0$ this forces $M^2=0$ by the scalar argument. Suppose both same-loop words are nonzero, so $x=0$. Project the identity to maps from $\ker Q$ into $V/\operatorname{im}P$. Only the term $y_1 P_1 N Q_1$ survives. Since the projection of $P_1$ is injective and $Q_1$ restricted to $\ker Q$ is surjective by the directness argument, $y_1=0$. Multiply on the left by $Q$ to get
$$
(y_2 M N+z_1 N M)Q=0.
$$
The two products are independent. In fact $M N$ proportional to $N M$ would make $\ker M$ invariant under $N$, and $N M=0$ would make $\operatorname{im}M$ invariant under $N$. Both are impossible since $M$ is singular and nonzero. Thus $y_2=z_1=0$, and analogously $y_0=z_0=0$ by multiplying on the right by $P$. This leaves $c N^2=0$, contradicting a nontrivial relation.

## 6. Iterating the return graph

Exactly one same-loop word vanishes. Forbidding two consecutive traversals of that loop leaves all nonzero products within the new language. If the retained loop has length $d$ and the other length $e$, every visit to the retained loop is followed either by another such visit immediately or by a single intervening traversal of the other loop. The new shared vertex is the old $v$ followed by the retained loop, of length $h+d$. The new loop lengths are $d,d+e$ and the letter counts add accordingly. A word of length $h+d$ other than the new shared vertex has unique extensions in both directions. Indeed inspect its $d$-edge path in the old graph. A choice of continuation is possible only at $v$ after a retained loop. This specifies the path, and the backward statement is the same. The two new isolated cycles are precisely the two paths between consecutive visits to the new shared vertex, and matching versus distinct outside labels give continued versus switched cycles as before. Thus the hypotheses repeat with new coprime lengths and determinant of letter counts of absolute value one. But $n\ge ab$ cannot hold for the unbounded products of these increasing pairs.

