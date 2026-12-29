# The sharp open-chain threshold for a periodic spectral gap

How much can cutting a spin ring into short open intervals raise the first positive energy?
Write $m$ for the number of tested **bonds**, $M=m+1$ for the number of open **sites**
and $N$ for the ring size. Define

$$
\begin{aligned}
 T_m&=1-\cos(\pi/M),\qquad x=m\sqrt{\max\{\gamma,0\}},\\
 L_m(\gamma)&=\min\left\{\frac{8}{m^2},
 (1-\cos(\pi/m))\left(1+\frac{8}{\max\{1,x-4\}}\right)\right\},\\
 B_m(\gamma)&=\max\left\{\frac{\gamma-T_m}{2},\,
 \frac{m\gamma-1}{\max\{1,m-1\}},\,
 \gamma-L_m(\gamma)\right\}.
\end{aligned}
$$

**Finite-volume theorem.** Let $1\le m<N$. On a finite-dimensional complex Hilbert
space take $0\le h_i\le I$, $i\in\mathbb Z/N$, with $[h_i,h_j]=0$ at cyclic
distance at least two. Write $H=\sum_i h_i$ and $W_n(s)=\sum_{j=0}^{n-1}h_{s+j}$.
If every positive eigenvalue of every $W_m(s)$ is at least $\gamma$, every
positive eigenvalue of $H$ is at least $B_m(\gamma)$.

* One open-chain test suffices for translates of a single nearest-neighbor interaction.
  A common zero-energy vector on the ring turns the conclusion into a ground-space gap.
  With trivial kernel, the conclusion bounds the entire spectrum from below and says
  nothing about level spacing.
* **Optimal threshold at every length.** Even among frustration-free translation-invariant
  two-qubit projections, strict inequality $\gamma>T_m$ is necessary for a universal
  implication from this test to an eventual uniform positive periodic gap. For a
  gapless family, the least open gap on windows of length $m$ cannot exceed $T_m$
  in the limit inferior. In particular, $M^2 T_m\to\pi^2/2$.
* **Uniform additive error.** The loss is at most $8/m^2$. This order is necessary
  even for one fixed gapped qubit interaction. When $0<\gamma_m\le1$ and
  $m^2\gamma_m\to\infty$, $B_m(\gamma_m)/\gamma_m\to1$.
* **Sharp additive asymptotics.** If $m^2\gamma_m\to\infty$ and $\gamma_m\to0$,
  then $M^2(\gamma_m-B_m(\gamma_m))\to\pi^2/2$. Every universal periodic
  lower bound loses at least that coefficient in the limit inferior. This includes
  $\gamma_m=1/m$. The coefficient is independent of this choice of sequence.
* For example, $\gamma=1/3$ on four sites gives more than $1/60$ on every ring
  of at least four sites. A gap $1/2$ on 101 sites gives at least $0.49944$.

The constant $8$ and the slope $1/2$ are sufficient. The optimal quantitative
bound between threshold and one at fixed $m\ge3$ is left open.

## The obstruction and the comparison with earlier work

A qubit bond kills the parallel spins and, in the ordered basis $10,01$, acts by

$$
P=\begin{pmatrix}p&-t\\-t&1-p\end{pmatrix},
\qquad p(1-p)=t^2,\qquad 0\le t\le1/2.
$$

The all-up vector is a common zero. Neighboring bonds satisfy $P_iP_{i+1}P_i=t^2P_i$,
so their projected vectors have inner product at least
$-t\lVert P_i v\rVert\lVert P_{i+1}v\rVert$ in real part. Distant terms contribute
nonnegatively. For a positive open-chain eigenvalue, choose the largest
$\lVert P_j v\rVert/\sin((j+1)\pi/M)$. Testing the eigenvalue equation against
$P_jv$ gives the lower bound $1-2t\cos(\pi/M)$ in **every** spin sector.

It is attained by a one-down-spin wave with site amplitudes
$(p+t)\sin((j+1)\pi/M)-(1-p+t)\sin(j\pi/M)$, $0\le j\le m$.
On a ring the constant one-down-spin wave has energy $1-2t$. For $N\ge3$ the
unweighted three-site test gives this same lower bound. Thus for fixed
$0<t<1/2$, the exact open and periodic gaps differ by $2tT_m$, asymptotic
to $t\pi^2/M^2$. Given $T_m<\gamma\le1$, choose
$t=(1-\gamma)/(2(1-T_m))$. The open gap is $\gamma$ and the periodic gap is

$$
\frac{\gamma-T_m}{1-T_m}.
$$

This caps any universal bound from that local datum, even allowing the minimum
ring size to depend on the interaction. For $m=2$ it equals $B_2(\gamma)=2\gamma-1$,
so the transfer is exact. More generally if $T_m<\gamma_m\le1$, $\gamma_m\to g$
and $\delta_m$ is any universal periodic lower bound at $\gamma_m$, then

$
\liminf_{m\to\infty} M^2(\gamma_m-\delta_m)\ge(1-g)\pi^2/2,
$

since $\gamma_m-\delta_m\ge(1-\gamma_m)T_m/(1-T_m)$. Thus even the leading
constant in an additive estimate uniform over all $\gamma$ must be at least
$\pi^2/2$. For $g=0$ and $m^2\gamma_m\to\infty$, the cosine test below
matches the obstruction to leading order.

At $t=1/2$ the bond is the singlet projector. The periodic wave
with coefficients $\cos(2\pi j/N)$ has positive energy $1-\cos(2\pi/N)\to0$,
whereas the open gap is exactly $T_m$. This proves necessity including the
strictness at equality.

The spin-wave obstruction is classical. See
[Koma and Nachtergaele, Proposition 2 and Lemma 4](https://arxiv.org/pdf/cond-mat/9512120)
for the XXZ chain, with $2t=\Delta^{-1}$ in this normalization.
[Gosset and Mozgunov, Theorem 3 and §2](https://arxiv.org/pdf/1512.00088)
give threshold $6/(M(M+1))$ for translation-invariant frustration-free projector
chains with $M>2$ and $N>2M$, and identify the obstruction to improving the
leading coefficient below $\pi^2/2$. Here $T_m<6/(M(M+1))$ for every $M\ge4$.
[Anshu, Appendix B](https://arxiv.org/pdf/1909.01516) gives an inverse-square
estimate without translation invariance in a more general locality setting.
[Hughes, Theorems 9–14](https://hexagonmath.org/pdf/2612.00535v2) treats the sharp
four-site threshold for projections and $N\ge5$. The comparisons here concern
the threshold and the order of the additive error. The lower bounds on the
periodic gap need not be larger at every input.

## Why the sine appears

For the singlet spin wave at long wavelength the local departures from a constant
are approximately linear in the site. Their squared norm grows cubically with the
interval length. Adding the two outer sites therefore contributes a squared norm
proportional to $n^2$. Weighting that increment by $\sin(n\pi/(2M))/n$ produces
a sine after taking norms. For a general chain the local projection replaces
subtraction of the constant. Two inequalities below control the change in its
norm and energy together. They allow the same sine without assuming that the
low-energy sector consists of spin waves.

### Interval projections and their boundaries

The case $\gamma\le0$ is immediate, so suppose $\gamma>0$.
Take $Hv=\lambda v$ with $\lambda>0$ and $E=\langle Hv,v\rangle>0$. Use real
parts of all inner products. Write $z_I$ for the orthogonal projection of $v$
onto $(\ker W_I)^\perp$ and $z_n(s)$ for the length-$n$ interval at $s$. Put

$$
 A_n=\sum_s\lVert z_n(s)\rVert^2,\qquad
 D_n=\sum_s\langle H z_n(s),z_n(s)\rangle,\qquad A_{-1}=A_0=D_0=0.
$$

The kernel of a positive sum is the intersection of the kernels. Hence
$h_j z_I=h_jv$ for $j\in I$, and $z_I$ sees $z_J$ as $v$ when $I\subseteq J$.
In particular $A_n$ increases, $A_1\ge E$, and $\gamma A_m\le m E$.
If $J$ includes both neighbors of $I$, $H z_I$ belongs to $(\ker W_J)^\perp$.
Indeed the exterior commutes with $W_I$ and preserves its support. Thus
$\langle H z_I,z_J\rangle=\lambda\lVert z_I\rVert^2$.

For $1\le n<m$ consider either neighbor $p$ of an interval $I$ of length $n$.
Let $x,y,z$ be the projections for $I$ with the nearest term removed, $I$ itself,
and $I$ enlarged by $p$, respectively. Write $[u,w]=\langle pu,w\rangle$,
$e=[v,v]$, $b=[y,v]$, $q=[y,y]$, $u=[x,x]$. Then
$[x,y]=[x,v]=u\le e$ and $pz=pv$. Apply $p\le I$ to $(z-y)-(y-x)$ and positivity
to $2y+(a-1)v-(a+1)x$. Orthogonality of the increments gives

$$
\begin{aligned}
 e+4(q-b)-u&\le\lVert z\rVert^2-\lVert x\rVert^2,\\
 (a+1)^2u&\le4q+4(a-1)b+(a-1)^2e.
\end{aligned}
$$

Sum over both ends and all starts. The terms lying farther outside commute with
the interval, so $\sum b\le\lambda A_n-nE$ and $\sum(q-b)=D_n-\lambda A_n$.
With $S_n=A_{n+1}-A_{n-1}$ this gives, for any $a\ge0$,

$$
\begin{aligned}
 2(D_n-\lambda A_n)&\le S_n,\\
 (2a(n+1)-a^2)E-2a\lambda A_n&\le S_n.
\end{aligned}
\tag{1}
$$

Set $a=n+1$. Using the second square with coefficient $1$ and then $1/9$
(the latter suffices since $(n+2)^2\ge9$) gives the coupled bounds

$$
\begin{aligned}
 U_n&=S_n-(n+1)^2 E+2(n+1)\lambda A_n\ge0,\\
 D_n&\le n(n+2)E/2+9U_n/16-n\lambda A_n.
\end{aligned}
\tag{2}
$$

Both displays hold at $n=0$ by $A_1\ge E$.

### One trial vector, three profiles

Use concentric intervals of lengths $m,m-2,\ldots$. For nonnegative decreasing
weights $f_n$ put $d_n=f_n-f_{n+2}$. The trial in a length-$k$ interval is
$f_k z_k+\sum_{n=k-2,k-4,\ldots>0}d_nz_n$. Its total squared norm $P_k$ and
the interior contribution $J_k$ to its energy obey

$$
\begin{aligned}
 P_{n+2}-P_n&=f_{n+2}^2(A_{n+2}-A_n),\\
 J_{n+2}-J_n&=d_n^2 D_n+2\lambda d_n f_{n+2} A_n,\\
 \gamma P_m&\le m f_m^2 E+J_m,
\end{aligned}
\tag{3}
$$

where $P_0=J_0=J_1=0$ and $P_1=f_1^2 A_1$. Explicitly, with $Y_k$ the sum
of the terms strictly inside the outer interval, put
$J_k=\sum_s(\langle HY_k,Y_k\rangle+2\lambda f_k\langle Y_k,v\rangle)$.
The first identity uses
orthogonality. The energy bound evaluates the outer term exactly with $W_m$,
uses $H$ on the strict interior, and discards nonnegative exterior contributions
to the mixed terms.

**Linear test.** It suffices to handle $m\ge3$ and $x=m^2\lambda\ge3$.
The unweighted estimate below handles shorter lengths. Otherwise the sine
test gives $m^2(\gamma-\lambda)\le m^2 T_m+x<8$.
Take $s>0$ solving $(x+2)s^2=2+6s$ and $f_n=m(1+s)-n$.
Then $s\le3/2$ and $s(x(x+8)s^2-2x-64)=(3/2-s)(12s^2-6s+7)+3/2>0$.
Set $P^\circ=P_m-f_m^2 A_m$ and $S=A_{m-1}$. From (1) and (3),

$$
\begin{aligned}
 (\gamma-\lambda)P^\circ&\le m f_m^2E+(2-\gamma f_m^2)S,\\
 8\lambda P^\circ&\ge m^3\lambda f_m^2 E-64S.
\end{aligned}
\tag{4}
$$

For the first line, the two-step difference of $J_n-\lambda(P_n-f_n^2 A_n)$
is $4(D_n-\lambda A_n)\le2 S_n$. Sum over matching parity and use $A_m\ge S$.
For the second line, use $w=f_n-1$ and $a=w/4$ in (1). Each step of
$8\lambda(P_n-f_n^2 A_n)$ is at least
$(32w(n+1)-4w^2)E-64 S_n$. The polynomial
$2n^3+6n^2 f_n-2n f_n^2+6(n-3)$ has exactly this first coefficient as its
two-step difference, is nonpositive at zero and one, and is at least
$m^3\lambda f_m^2$ at $m$. If $\gamma\ge\lambda+8/m^2$, (4) would imply
$\lambda m^2(\gamma f_m^2-2)\le64$ since $S>0$, contradicting the choice of $s$.

**Cosine test for long intervals.** Suppose $m\ge2$ and $\gamma\ge\lambda>0$.
Put $\alpha=\pi/m$, $C=1-\cos\alpha$, $f_n=\cos(n\alpha/2)$ and
$Q_n=P_n-f_n^2 A_n$. The identity $d_n^2=2C(1-f_{n+1}^2)$ exchanges the two
parities. Indeed the two-step increment of $J_n-\lambda Q_n$ is
$d_n^2(D_n-\lambda A_n)\le C(1-f_{n+1}^2)S_n$. The right side equals the increment
of $C(A_{n-1}-P_{n-1})$ by (3). Taking $P_{-1}=0$ and using $f_m=0$ gives

$
 (\gamma-\lambda)P_m\le C(A_{m-1}-P_{m-1}).
$

Write $b=\sqrt{\gamma}$. To estimate both sides at once set

$
 w_n=f_n^2-f_{n+2}^2=\sin((n+1)\alpha)\sin\alpha,\qquad
 \Phi_n=\frac{\sin((n-1)\alpha)}{2\sin\alpha}-\frac{n-1}{2}\cos(n\alpha).
$

Then $\Phi_0=\Phi_1=0$, $\Phi_{n+2}-\Phi_n=(n+1)w_n$ and
$Q_{n+2}-Q_n=w_n A_n$. In (1) take $a=2/b$. Multiply by $\gamma m w_n/4$
and use $0\le m w_n\le4$. Summing the two-step differences gives

$
 m\big((b\Phi_n-1+f_n^2)E-b\lambda Q_n\big)
 \le\gamma A_{n-1}\le mE .
$

Since $\Phi_m=m/2$ and $\Phi_{m-1}=m(1-f_{m-1}^2)-m/2$, this yields
$b\lambda P_m\ge(x/2-2)E$ and
$b\lambda(A_{m-1}-P_{m-1})\le(x/2+2)E$. Hence

$
 (\gamma-\lambda)(x-4)\le C(x+4).
$

For $x\ge5$ this gives the cosine term in $L_m$. At $x\le5$ the term
is $9C\ge8/m^2$ since $m^2 C\ge4$ for $m\ge2$. The clipped denominator
therefore leaves the estimate unchanged. Since $m^2 C\to\pi^2/2$,
$m^2 L_m(\gamma_m)\to\pi^2/2$ whenever $m^2\gamma_m\to\infty$.

### Recovering the sharp threshold

First use the second moments $F_r=\sum_s\lVert W_r(s)v\rVert^2$.
The sequence $F_r-r\lambda E$ is symmetric under $r\leftrightarrow N-r$ by
complementation. It is convex for $1\le r\le N-1$ since each interior
second difference is $2\sum_s\langle h_s v,h_{s+r}v\rangle\ge0$.
Thus $F_r\le[1+(r-1)\lambda]E$ as $F_1\le E$. Testing the window spectrum gives

$$
m\gamma\le1+(m-1)\lambda .
\tag{5}
$$

An estimate of the **last** increment is needed to match both parities.
Sum the $m$ prefix Hamiltonians applied to $v$ into a linear ramp $R$.
Its total squared norm is $\sum_{r=1}^m rF_r$, by expanding one new prefix
at a time and using that a difference of prefixes is an interval. The same
holds for suffixes. Pair the prefix ramp with $z_m$ minus the projection on
the last $m-1$ terms, and reverse for the suffix ramp. Only the added term
survives. The two overlaps together are at least $m((m+1)E-\lambda A_{m-1})$.
Expanding the two squared distances and using (5)'s second-moment bound gives

$$
A_m-A_{m-1}\ge m(m+1)E/2-m\lambda A_m-m(m^2-1)\lambda E/3 .
\tag{6}
$$

For $m\ge2$ put $T=T_m$, $\theta=\pi/(2M)$ and $f_n=M\sin(n\theta)/n$
with $f_0=\pi/2$. For $n\le m$, $f_n\ge1$. For $n+2\le m$,
$0\le d_n\le2/M$ and $9d_n^2/16\le T/2$.
Indeed $-(\sin x/x)'$ increases to $4/\pi^2$ on $[0,\pi/2]$, and
$T M^2=2M^2\sin^2\theta\ge9/2$ by comparison with $\theta=\pi/6$.
The sine recurrence reads

$$
(n+4)d_{n+2}=n d_n+2(n+2)T f_{n+2},\qquad
3d_1=2T f_1,\qquad (m+2)d_m=2 f_m .
$$

Here are the cancellations in the variational comparison. Set
$K_n=-n(n+2)f_n d_n/2+Tn(n+1)/4$,
$b_n=(n+2)f_n d_n-nT/2$,
$c_n=b_n-2nT(f_n^2-1/2)$ and

$$
Z_n=J_n-(T+2\lambda)P_n+2\lambda f_n^2A_n
     +T(A_n-A_{n-1})/2-K_n E-\lambda b_n A_n .
$$

By (2), (3) and the sine recurrence,

$$
\begin{aligned}
Z_{n+2}-Z_n\le{}&
 -(T/2-9d_n^2/16)U_n-T(f_{n+2}^2-1/2)U_{n+1}\\
 &-\lambda c_{n+2}(A_{n+2}-A_n)\\
 &-2\lambda(n+2)T(f_{n+2}^2-1/2)(A_{n+2}-A_{n+1}).
\end{aligned}
$$

All terms are nonpositive since $c_{n+2}=n f_{n+2}d_n+(n+2)T/2$.
Also $Z_0=0$ and $Z_1\le0$. Keep the third term at the last step.
Substitution of (6) and $(m+2)d_m=2f_m$ gives

$$
(\gamma-T-2\lambda)P_m
\le\lambda\left(\frac{Tm(m^2-1)}6 E-c_m(A_m-A_{m-2})\right).
$$

If $\gamma>T+2\lambda$, (5) gives $mT\le1$ and $m\gamma\le2$. Consequently
$c_m=2(1-mT) f_m^2+mT/2\ge1/2$. From (2) and $\gamma A_m\le m E$,
$A_m-A_{m-2}\ge m^2 TE/\gamma\ge Tm^3 E/2$, a contradiction. For $m=1$,
(5) already gives $\gamma\le T_1=1$.

## Verified statements

From the repository root run `lake build QICLean.ManyBody.Hamiltonian.OptimalGapThreshold`.
The public import `QICLean` exposes all the statements below.

| Subject | Declarations |
|---|---|
| Ring criterion and relative limit | [`cyclic_gap_of_window_gaps`, `tendsto_intervalGapBound_div`, `tendsto_intervalGapLoss`](../../QICLean/Spectral/Gap/IntervalGap.lean) |
| Open and periodic spin Hamiltonians | [`gap_translationInvariant_of_chainTranslates`, `isGapped_translationInvariant_of_chainTranslates`](../../QICLean/ManyBody/Hamiltonian/IntervalGap.lean) |
| Boundary inequalities | [`IsChain.growth`, `diagonal_sub_le`, `shell_bounds`](../../QICLean/Spectral/Gap/IntervalGrowth.lean) |
| Trial and ramp | [`gap_mul_trialMass_le`](../../QICLean/Spectral/Gap/IntervalTrial.lean), [`endpoint`](../../QICLean/Spectral/Gap/IntervalRamp.lean) |
| Cosine test and optimal leading loss | [`cosine_bound`](../../QICLean/Spectral/Gap/IntervalCosine.lean), [`tendsto_intervalGapBound_loss`](../../QICLean/ManyBody/Hamiltonian/OptimalGapThreshold.lean) |
| Linear and sine tests | [`localization_bound`](../../QICLean/Spectral/Gap/IntervalLocalization.lean), [`eigenvector_bound`](../../QICLean/Spectral/Gap/IntervalVariational.lean) |
| Spin waves and full-space bounds | [`XXZBond.open_eigenvalue`, `open_isGapped`, `ring_isGapped`, `ring_singlet_gapless`](../../QICLean/ManyBody/Hamiltonian/SingletGap.lean) |
| Optimality and limits | [`isPeriodicGapThreshold_iff`, `optimalPeriodicGapThreshold_eq`, `tendsto_optimalPeriodicGapThreshold`, `tendsto_xxz_gap_difference`](../../QICLean/ManyBody/Hamiltonian/OptimalGapThreshold.lean) |
| Universal bounds | [`exists_pos_periodicGapBound_iff`, `exists_qubit_gap_obstruction`, `IsPeriodicGapBound.le_qubit`, `isPeriodicGapBound_two_iff`, `periodicGapBound_loss_eventually`](../../QICLean/ManyBody/Hamiltonian/OptimalGapThreshold.lean) |
